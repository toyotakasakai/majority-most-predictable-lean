# STATUS

| 結果 | リーンの名前 | 状態 |
|---|---|---|
| Theorem 1(a) | `Theorem1a` | 検証済み(`theorem1a`) |
| Theorem 1(b) | `Theorem1b` | 検証済み(`theorem1b`) |
| Theorem 1 最後の文 | `Theorem1_dstar` | 検証済み(`theorem1_dstar`) |
| Theorem 2(a) | `Theorem2a` | 検証済み(`theorem2a`、`Paper/Theorem2.lean`) |
| Theorem 2(b) | `Theorem2b_given_LLT` | 前提付きで検証済み(`theorem2b_given_LLT`、`Paper/Theorem2b.lean`)。前提は局所極限定理 `LocalLimitTheorem`(Durrett PTE5 Thm 3.5.3 の特別な場合、TRANSLATION.md 参照) |
| Proposition 1 | `Proposition1` | 検証済み(`proposition1`、`Paper/Proposition1.lean`)。論文の Step 3 の「隣り合う列」の議論を、先頭から k 票を −1 にした列の帰納法で書いた |
| Proposition 2 | `Proposition2` | 検証済み(`proposition2`、`Paper/Proposition2.lean` と `Paper/Prop2Comp.lean`)。有限和はカーネルの `decide +kernel` で計算(Prop2 ファイル単体のコンパイル約35秒) |
| Proposition 3 | `Proposition3_given_BE` | 前提付きで検証済み(`proposition3_given_BE`、`Paper/Proposition3.lean` と `Paper/Prop3Gauss.lean`)。前提はベリー・エシーン(Tyurin arXiv:0912.0726v1 不等式(1)+Thm 7 の特殊化、定数は ∃C)。CLT は Mathlib の特性関数とレヴィの連続性定理 |
| Corollary 1(命題3(a)の系) | `Corollary3_given_BE` | 前提付きで検証済み(`corollary3_given_BE`、`Paper/Corollary3.lean`)。前提は命題3と同じベリー・エシーン。命題3(a)の上界→0、Φの連続性・Φ(∞)=1・Φ(0)=½ から |

2026-12-17 05:58 UTC: 著者が定理2(a)を含む文を再承認。PASS (4 results)。
2026-12-17 08:51 UTC: 著者が定理2(b)と前提(局所極限定理)を承認。`./check.sh` は RESULT: PASS (5 results)、second checker: ok。
2026-12-17 09:25 UTC: 著者が命題1の文を承認。`./check.sh` は RESULT: PASS (6 results)、second checker: ok。未着手: 命題2、命題3。
2026-12-17 10:00 UTC: 著者が命題2の文を承認。`./check.sh` は RESULT: PASS (7 results)、second checker: ok、全体 42 秒。未着手: 命題3。
2026-12-17 10:37 UTC: 著者が命題3の文と前提(ベリー・エシーン)を承認。`./check.sh` は RESULT: PASS (8 results)、second checker: ok、全体 1分52秒。
2026-12-17 16:21 UTC: 著者が系(`Corollary3`)の文を承認。`./check.sh` は RESULT: PASS (9 results)、second checker: ok、全体 1分13秒。

2026-12-17 05:41 UTC: 著者が文を承認し、`./check.sh approve` を実行。`./check.sh` の結果は RESULT: PASS (3 results)、second checker: ok。
リーン 4.37.0、Mathlib v4.37.0(`lean-toolchain`、`lake-manifest.json`)。前提に置いた定理はなし。

2026-12-17: check.sh は「承認されていない」の1項目だけで FAIL。ビルド、各証明が文を証明すること、公理の検査は通過。nanoda を手動で試すと 16361 個の宣言を誤りなく検査した。

## 環境メモ
- releases.lean-lang.org と cache.mathlib.org は通信制限で使えなかった。リーンは GitHub の release から取得し、Mathlib はソースから必要部分だけビルドした(4コアで約40分)。
- check.sh が使う `leanexport`(lean4export)と `nanoda_bin` は GitHub から取得してビルドする。

## 証明の方針(論文と違う所。実装済み)
- Lemma 1(二項係数による符号の補題)は、二項係数を使わず、K(u,y) = Σ_{s(x)=u} P(y∣x) についての「|v − s(y)| ≤ |w − s(y)| かつ v ≡ w (mod 2) ならば K(w,y) ≤ K(v,y)」を n についての帰納法で示した。
- Step 5(等号の必要性)の y = (1,0,…,0) の計算は、置換で平均を取って Σ_x μ(x) f(x) s(x) に帰着させた。
- Theorem 1(b) の「margin 1 が最も難しい」は、1票を −1 から +1 に替えると d* の正答率が下がらないことを、y の j 成分の符号を替える全単射で示した。
- V_p(f) が最大値として存在することは、予報の集合がコンパクトであることから示した。

## 定理2(a)の証明の方針(論文と違う所)
- E[sgn(s(Y)) | X = x1] を、票の並びについての漸化式 `Tl` で計算した。x1 は先頭 m+1 票が 1、残り m 票が −1 の列。
- 二項分布の漸化式 b_{a+1}(k+1) = p·b_a(k) + (1−p)·b_a(k+1) から、W_{n+2} = W_n + U の分解(論文 Step 2)を和の等式 `Rg_succ` として示した。
- r_2 < r_0(論文 Step 3)は論文と同じ相加相乗平均の議論。

## 再検査の方法
検査には PATH に `~/bin`(leanexport → lean4export、nanoda_bin)とリーン本体が要る。
