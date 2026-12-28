#!/usr/bin/env python3
"""Check the files submitted to Git, before installing any build dependencies."""
import json
from pathlib import Path
import re
import subprocess

from audit import ALLOWED, require

files = set(subprocess.check_output(['git', 'ls-files', '-z'], text=True).split('\0')[:-1])
required = {'formalization.yaml', 'README.md', 'LICENSE', 'comparator.json',
            'Challenge.lean', 'Solution.lean', 'Audit.lean', 'EL.lean', 'SHA256SUMS'}
require(required <= files, f'missing files: {required - files}')
temporary = re.compile(
    r'(^|/)(\.lake|\.env(\.[^/]*)?|\.ssh|\.aws|\.netrc|\.git-credentials|__pycache__|'
    r'node_modules|\.DS_Store|id_rsa|id_ed25519|credentials(\.\w+)?|hosts\.yml)(/|$)'
    r'|(~|\.(tmp|swp|bak|orig|rej|pyc|olean|ilean|o|so|key|pem|p12|pfx|bundle|zip))$', re.I)
secret = re.compile(
    r'-----BEGIN (?:[A-Z0-9 ]+ )?PRIVATE KEY-----|gh[pousr]_[a-zA-Z0-9]{30,}|'
    r'github_pat_[a-zA-Z0-9_]{40,}|(?:AKIA|ASIA)[A-Z0-9]{16}|sk-[\w-]{32,}|'
    r'https?://[^\s/@]+:[^\s/@]+@|(?i:\b(?:password|secret|api_key|access_token|'
    r'gh_token|github_token)\s*[:=]\s*["\x27]?[\w+/=-]{12,})')
modules = []
for name in sorted(files):
    path = Path(name)
    require(path.is_file() and not path.is_symlink(), f'not a regular file: {name}')
    require(not temporary.search(name), f'unexpected file: {name}')
    data = path.read_bytes()
    require(b'\0' not in data, f'unexpected binary file: {name}')
    source = data.decode()
    require(not secret.search(source), f'possible credential in {name}')
    if name.endswith('.lean'):
        modules.append(name)
        lines = source.splitlines()
        require(lines and lines[0] == 'module', f'missing module header: {name}')
        require(len(lines) <= 10000, f'too many lines: {name}')
        if name == 'Challenge.lean':
            require(len(lines) <= 1000 and len(data) <= 100 * 1024, 'challenge too large')
            print(f'{name}: {len(lines)} lines, {len(data)} bytes')
        else:
            require(not re.search(r'(?m)^(?:public )?import Challenge\b', source),
                    f'comparison template imported by {name}')

require('allowNonModules' not in Path('lakefile.toml').read_text(), 'non-module option')
require('Apache License' in Path('LICENSE').read_text() and
        'Version 2.0, January 2004' in Path('LICENSE').read_text(), 'license mismatch')
config = json.loads(Path('comparator.json').read_text())
require(set(config) == {'challenge_module', 'solution_module', 'theorem_names',
                        'permitted_axioms'}, 'unexpected comparator keys')
require((config['challenge_module'], config['solution_module']) == ('Challenge', 'Solution'),
        'unexpected comparison modules')
require(len(config['permitted_axioms']) == 3 and set(config['permitted_axioms']) == ALLOWED,
        'unexpected permitted axioms')
names = config['theorem_names']
require(len(names) == len(set(names)) == 6, 'expected six distinct comparison theorems')
for name in ['Challenge.lean', 'Solution.lean']:
    decls = re.findall(r'^theorem\s+(\S+)', Path(name).read_text(), re.M)
    require(['EL.Palomar.' + decl for decl in decls] == names, f'target mismatch: {name}')
listed = re.findall(r'^\s*- lean: "([^"]+)"', Path('formalization.yaml').read_text(), re.M)
require(listed == names, 'formalization targets do not match comparator')
print(f'PASS {len(files)} tracked files, {len(modules)} modules, {len(names)} targets')
print('PASS no credential patterns or temporary files detected')
