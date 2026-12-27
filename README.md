# Wolstenholme 素数と調和数の可除添字

**全素数についての Eswarathasan–Levine 有限性予想自体は未解決です。** 本プロジェクトで証明するのは、Wolstenholme 素数に限った最小値 7、濃度の二分法、等号条件、および $p=2{,}124{,}679$ における集合の完全決定です。新規性や他の素数での計算結果については主張しません。

Lean 4.36.0 と Mathlib v4.36.0 を使用します。ライセンスは Apache-2.0 です。

## 定義と主定理

[固定コミットの定義](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean) を名前空間ごと `EL/Basic.lean` に収録しました。Mathlib の `harmonic` は $H_n=\sum_{i=1}^n 1/i$ を有理数として定義します。`EL.J` は次の定義の略記です。

```lean
def harmonicNumDivisibleSet (p : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ (p : ℤ) ∣ (harmonic n).num}
```

$W(p)$ は「$p$ が素数で $p^3\mid\operatorname{num}(H_{p-1})$」です。$W(p)$ の下で $C=H_{p-1}/p^3$ は分母が $p$ と互いに素なので、$c=C\bmod p$ を $0\le c<p$ で定められます。

$$
Z=\{0\le a<p:H_a\equiv0\pmod p\},\qquad
Q=\{0\le a<p:H_a\equiv-c\pmod p\},\qquad
z=|Z|,\quad q=|Q|.
$$

`EL.mem_Z_residue` と `EL.mem_Q_residue` が有限集合の実装をこの合同式と結び付けます。$0$ は $Z$ に含め、$J_p$ から除きます。無限集合も扱うため、下限と二分法には拡張自然数値の `Set.encard` を用います。等号条件には `Set.ncard` 版もあります。

| 内容 | Lean 宣言 |
|---|---|
| 任意の $W(p)$ で $7\leq\lvert J_p\rvert$ | `EL.lower` |
| 7 元または 11 元以上。後者には無限集合も含む | `EL.gap` |
| 7 元であることと $z=2$ かつ $q=0$ が同値 | `EL.iff_seven`, `EL.iff_seven_ncard` |
| 等号時の集合を $p$ の式で表示 | `EL.classification` |
| すべての $W(p)$ にわたる最小値が実際に 7 | `EL.minimum_seven` |
| 具体素数での素数性と 3 乗可除性 | `EL.prime2124679`, `EL.cubic2124679` |
| 半区間で零点は 0 のみ。全区間で第 2 の剰余は現れない | `EL.half_zero2124679`, `EL.no_lift2124679` |
| 具体的な集合、濃度、有限性、最大元 | `EL.explicit2124679`, `EL.card2124679`, `EL.finite2124679`, `EL.maximum2124679` |
| 7 個の付値と 4 桁以上の排除 | `EL.valuations2124679`, `EL.no_four_digits` |

## 計算結果

$p=2{,}124{,}679$ では $c=812{,}187$、$-c\bmod p=1{,}312{,}492$、$Z=\{0,p-1\}$、$Q=\varnothing$ です。したがって $z=2$、$q=0$ です。

| $p$ 進桁数 | 添字 | 十進表示 | $v_p(H_n)$ |
|---:|---|---:|---:|
| 1 | $p-1$ | 2,124,678 | 3 |
| 2 | $p^2-p$ | 4,514,258,728,362 | 2 |
| 2 | $p^2-1$ | 4,514,260,853,040 | 2 |
| 3 | $p^3-p^2$ | 9,591,350,720,717,445,798 | 1 |
| 3 | $p^3-p^2+p-1$ | 9,591,350,720,719,570,476 | 1 |
| 3 | $p^3-p$ | 9,591,355,234,976,174,160 | 1 |
| 3 | $p^3-1$ | 9,591,355,234,978,298,838 | 1 |

付値の型は Mathlib の `padicValRat` です。最終行が最大元であり、$n\ge p^3$ のすべてを排除しています。

## 証明の流れ

1. `EL.Div` で、正整数 $k$ に対し、$p^k$ が既約分子を割ることと $x/p^k$ の分母が $p$ で割り切れないことの同値を証明します。この分母条件を `Reg` と書きます。
2. `EL.Blocks` では、$1\le i<p$ に対して $i$ と $p-i$ を対にします。分母の積の差は $(mp+i)(mp+p-i)-i(p-i)=m(m+1)p^2$ です。対の逆数和の分子が $(2m+1)p$ になるので、平行移動した対の和と、元の対の和の $2m+1$ 倍との差は法 $p^3$ で消えます。全体を足し、2 が可逆なことを使います。
3. $0\le a<p$ で $H_{mp+a}-H_m/p-H_a$ は $p$ の倍数です。$a$ が $0$ または $p-1$ のときは、$H_{mp+a}-H_m/p$ が $p^3$ の倍数になります。ここで有理数が $p^k$ の倍数であるとは、$p^k$ で割った結果が `Reg` を満たすことです。
4. `EL.Digits` が $J_p$ の親子関係を導出します。2 桁の端点から 3 桁へのリフトでは末尾が $Z$ に属することが条件です。そのうち 4 個の 3 桁の端点では $H_n/p\equiv C\pmod p$ なので、さらに次の桁が存在するかは $Q$ で決まります。$q$ はこの共通の剰余条件を満たす桁の数です。
5. `EL.Tree` は 7 個の必須添字を数えます。$Z$ に内点が 1 個あれば、1 桁に 1 個、2 桁に 1 個、3 桁に 2 個が追加されます。$Q$ に桁が 1 個あれば、4 桁に 4 個が追加されます。逆に $z=2$ かつ $q=0$ のときは 4 桁の添字がありません。どの添字も最終桁を除くと 0 または再び $J_p$ の元になるため、強い帰納法でそれ以降の全桁も除外できます。
6. `EL.Orders` で、$q=0$ なら $C$ は法 $p$ で非零であることを使い、各段の付値を決定します。

### リフト条件の桁の数え方

$b,d\in\{0,p-1\}$ とし、$m=(p-1)p+b$、$n=mp+d$ と置きます。$m$ は 2 桁で、$n$ は 3 桁です。`EL.two_digit_coefficient` と `EL.lift_two_to_three` から

$$
\frac{H_m}{p^2}\equiv\frac{H_n}{p}\equiv C\pmod p
$$

が得られます。`EL.mem_Q_two` と `EL.mem_Q_three` は、どちらの係数で判定しても同じ集合 $Q$ が得られることを証明します。この係数が実際に子の有無を分けるのは、3 桁の $n$ にもう 1 桁を付けるときです。`EL.fourth_rule` は任意の $a<p$ について $np+a\in J_p$ と $a\in Q$ の同値を述べます。$q=0$ のときも 3 桁の 4 元は残ります。

## 証明書と負荷

`EL.Scan` の `walk` は各桁で逆元を計算せず、分子と分母を別々に更新します。法 $p$ で $H_i$ を表す組を $(N,D)$、法 $p^4$ で $H_i+H_{p-1}-H_{p-1-i}$ を表す組を $(U,V)$ とします。初期値は両方とも $(0,1)$ です。$w=i(p-i)$ とすると更新式は

$$
(N',D')=(iN+D,iD)\bmod p,\qquad
(U',V')=(wU+pV,wV)\bmod p^4
$$

です。すべての正の接頭区間で $N'\ne0$、$(N'+cD')\bmod p\ne0$ を検査し、ブロックの末尾で 4 つの値をすべて照合します。`EL.walk_sound` と `EL.sound` がそれぞれ、検査と帰納的仕様の関係、仕様と有理数の関係を証明します。

- $1{,}062{,}339=518\times 2{,}048+1{,}475$ より、合計 519 ブロックです。各ブロックの検査は Lean の `decide +kernel` を使います。
- 中点では $p-1-i=i$ なので、$U/V$ は全体の $H_{p-1}$ を表します。$V$ が法 $p$ で可逆であり $Vcp^3\equiv U\pmod{p^4}$ であることから、$H_{p-1}\equiv cp^3\pmod{p^4}$ が分かります。
- `EL.reflect` が $H_a\equiv H_{p-1-a}\pmod p$ を証明します。これで半区間の結果がすべての桁に及びます。
- `scripts/reproduce.py` は各項の逆元を直接取る検算も併走させ、証明書をバイト単位で照合します。Python の出力を Lean の仮定として利用する箇所はありません。

初回の証明書単体の実測は 35.315 秒、最大 RSS は 538,704 KiB でした。この測定にはプロジェクト全体のコンパイル時間は含みません。最終構成でのビルド時間は `audit_log.txt` を参照してください。

## 再現と監査

UTF-8 を扱える環境で elan と Python 3.10 以降を用意し、展開したディレクトリで実行します。

```bash
lake exe cache get
lake build
python3 scripts/audit.py
python3 scripts/reproduce.py
```

`scripts/audit.py` はバージョン、禁止識別子、ビルド結果、全公開定理に対する `#print axioms` の出力を検査し、`audit_log.txt` を更新します。許容する依存先は `propext`、`Classical.choice`、`Quot.sound` に限ります。証明書の各非公開補題も最終定理の依存関係を通じて監査されます。`scripts/reproduce.py --write` で証明書を再生成できます。再生成時は再度ビルドと監査を実行してください。

本プロジェクトでは `lean-toolchain` と `lake-manifest.json` に依存関係を固定しました。検証時はローカルに保持していた Mathlib と依存パッケージを Lake のローカル設定で参照しました。Mathlib 本体のソースツリーと設定ファイルを公式リリースと照合した記録は `verification.txt` にあります。配布物は標準の Git 取得設定を使用し、ローカル設定とビルド済みファイルを除いています。CI 定義を同梱し、リモートでの実行や公開は行っていません。

## 検証結果

プロジェクトのビルド出力を取り除いてから `lake build` を実行し、エラーと警告はともに 0 件でした。`lake --wfail build` も成功しました。19 個の Lean ファイルで禁止識別子は 0 件、公開定理 94 件の公理依存はすべて許容範囲内でした。

追加検証として、ビルド済みの証明を Lean 付属の `leanchecker` で再検査しました。この環境で `leanchecker -v EL` は一括実行時に終了コード 139 で停止しました。個別に実行すると、証明を含む 17 モジュールがすべて終了コード 0 で通りました。`EL.lean` はインポートのみです。一括実行の停止原因は特定できていません。Linux で個別検査を再現するには、ビルド後に次を実行します。

```bash
lake env python3 scripts/replay.py
```

## 参考資料

- [Formal Conjectures の対象ファイル](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean)。対象の集合定義と予想の範囲を確認できます。
- [Mathlib v4.36.0 の調和数定義](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Harmonic/Defs.lean)。
- D. W. Boyd, [A p-adic Study of the Partial Sums of the Harmonic Series](https://doi.org/10.1080/10586458.1994.10504298), Experimental Mathematics 3 (1994), 287–302.
- L. Carofiglio, G. Cherubini, A. Gambini, [On Eswarathasan–Levine and Boyd’s Conjectures for Harmonic Numbers](https://doi.org/10.1017/S0004972725100154), Bulletin of the Australian Mathematical Society 113 (2026), 15–25.
