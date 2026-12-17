# 定理1の翻訳:論文の文とリーンの文の対応

対象:`majority_is_most_predictable.md` の Theorem 1(a)、(b)、および最後の文(d* が最大を達成する)。
リーンの文は `Paper/Statements.lean`。リーン 4.37.0、Mathlib v4.37.0。

## 0. 前提に置いた既知の定理

なし。標準外の定理を前提に置いていません。`axiom` も使っていません。

## 1. 定義の対応(論文 Section 3)

| 論文 | リーン | 備考 |
|---|---|---|
| 票の列 x ∈ {−1,1}^n | `Votes n`:`Fin n → SignType` で全成分が 0 でないもの | `SignType` は −1, 0, 1 の3値の型 |
| 見えた列 y ∈ {−1,0,1}^n | `Seen n`:`Fin n → SignType` | 0 は見えなかった票 |
| s(x) = x₁+⋯+xₙ | `sumV x`(整数) | |
| rule f : {−1,1}^n → [−1,1] | `f : Votes n → ℝ` と `IsRule f`(−1 ≤ f(x) ≤ 1) | |
| anonymous | `Anonymous f`:s(x) = s(x′) ならば f(x) = f(x′) | 「s だけで決まる」と同値 |
| neutral | `Neutral f`:f(−x) = −f(x) | |
| M_n | `majority n`:s(x) > 0 なら 1、それ以外は −1 | |
| 各票が確率 p で独立に見える | `condProb p y x = ∏ᵢ seeProb p xᵢ yᵢ` | 読み方1 |
| forecast d : {−1,0,1}^n → [−1,1] | `d : Seen n → ℝ` と `IsForecast d` | |
| accuracy (1) | `accuracy p f d x = (1 + f(x)·Σ_y d(y) P(y∣x))/2` | |
| 分布 μ | `IsDistribution μ`:μ ≥ 0、Σμ = 1 | |
| symmetric | `Symmetric μ`:全置換と x ↦ −x で不変 | |
| V_p(f, μ) | `predSet p f μ` の最大元(`IsGreatest`) | 読み方2 |
| V_p(f) | `guarSet p f` の最大元 | 読み方2 |
| d* | `sampleMajority`:s(y) の符号(1, 0, −1) | |

## 2. 定理の対応

### Theorem 1(a) → `Theorem1a`
- 論文:n ≥ 3 奇数、0 < p < 1、f は anonymous かつ neutral な rule。symmetric な μ すべてについて V_p(f, μ) ≤ V_p(M_n, μ)。等号は、μ で正の確率をもつ全ての列で f が M_n と一致するか、−M_n と一致するとき、かつそのときに限る。
- リーン(日本語訳):n 奇数、n ≥ 3、実数 p で 0 < p < 1、f が IsRule・Anonymous・Neutral、μ が IsDistribution・Symmetric のとき、実数 v, w が存在して、v は predSet p f μ の最大元、w は predSet p M_n μ の最大元、v ≤ w、そして v = w ⇔ [(μ(x) > 0 の全ての x で f(x) = M_n(x)) または (μ(x) > 0 の全ての x で f(x) = −M_n(x))]。
- 違い:なし(読み方2、3を参照)。

### Theorem 1(b) → `Theorem1b`
- 論文:同じ仮定で V_p(f) ≤ V_p(M_n)。
- リーン:実数 v, w が存在して、v は guarSet p f の最大元、w は guarSet p M_n の最大元、v ≤ w。
- 違い:なし(読み方2)。

### 最後の文 → `Theorem1_dstar`
- 論文:f = M_n のとき、V_p(M_n, μ) と V_p(M_n) の最大は d* が達成する。
- リーン:(1) d* は forecast である。(2) IsDistribution かつ Symmetric な全ての μ について、d* の値 `expectedAccuracy p M_n μ d*` が predSet p M_n μ の最大元である。(3) ある w が guarSet p M_n の最大元で、かつ x ↦ accuracy p M_n d* x の最小値である。
- 違い:(2) の μ を symmetric に限った(読み方4)。

## 3. 論文に書かれていない読み方(選んだもの)

1. **観測の確率**。「各票は確率 p で、票とも他の票が見えるかとも独立に見える」を、1票ごとの確率(yᵢ = xᵢ なら p、yᵢ = 0 なら 1 − p、それ以外は 0)の積として書いた。Appendix A の式 P(y∣x) = p^k(1−p)^{n−k}(yᵢ ∈ {xᵢ, 0} のとき、それ以外は 0)と同じ値になる。Appendix A の式を定義には使わず、独立性そのものを写した。
2. **最大値・最小値の存在**。論文の max と min を、`IsGreatest`(その集合に属し、かつ全ての元以上)と `IsLeast` で書いた。値が存在することまで文に含まれる。Mathlib の `sSup` は使っていない(上界がないときに 0 を返すため)。
3. **等号の条件**。「M_n または −M_n と一致する」を、「正の確率の列の全体で M_n と一致する」または「全体で −M_n と一致する」と読んだ。列ごとに M_n と −M_n を選んでよいという読み方は採らなかった(その読み方では等号が成り立たない例がある、と比較係が指摘)。
4. **d* の最適性の範囲**。最後の文の V_p(M_n, μ) は、(a) の文脈どおり symmetric な μ についての主張と読んだ。
5. **E_{p,μ}[f(X)d(Y)]** は Σ_x Σ_y μ(x) f(x) d(y) P(y∣x) と書いた。

## 4. 照合の記録

- 訳し戻し:コメントを除いた `Statements.lean` だけを別のエージェントに渡し、日本語に訳させた。
- 比較:その訳と論文を別のエージェントに渡した。結論は「食い違いなし、すべて同値」。
- 数値試験:リーンの定義をそのまま写した Python(有理数で厳密計算)で、n = 3、p = 1/2 を計算した。リーンの中での計算ではない。
  - V_p(M_3, μ_3) = 3/4。論文 Section 2 の 75 percent と一致。
  - d* の値も 3/4。
  - min_x accuracy(M_3, d*) = 11/16。論文 Section 2 の 11/16 と一致。
  - Section 2 の変わった rule(1票か3票で A が勝つ)は V = 9/16 で、3/4 より小さい。
- 仮定が空でないこと:M_n が rule・anonymous・neutral であることと、一様分布が symmetric な分布であることを、証明の段階でリーンで示す予定。

---

# 定理2(a)の翻訳(2026-12-17 追加)

`Statements.lean` の末尾に `binomPMF`、`probDiff01`、`Theorem2a` を追加した。定理1の部分は1文字も変えていない(追加前のファイルとの差分は追加行だけ)。前提に置いた既知の定理はない。

## 定義の対応

| 論文 | リーン | 備考 |
|---|---|---|
| B_n:試行 (n−1)/2 回、成功確率 p の二項分布 | `binomPMF m p k = C(m,k)·p^k·(1−p)^(m−k)` | 二項分布の確率関数の式そのもの。m−k は自然数の引き算だが、使うのは k ≤ m だけ |
| B_n と B_n′ は独立 | 2つの確率の積 | |
| ℙ(B_n − B_n′ ∈ {0,1}) | `probDiff01 m p = Σ_{k=0}^{m} Σ_{l=0}^{m} [k−l ∈ {0,1}]·binomPMF(k)·binomPMF(l)` | k−l は整数の引き算(`(k : ℤ) - l`)で、切り捨てなし |
| (n−1)/2 | `(n - 1) / 2`(自然数) | n が奇数で n ≥ 3 なので、引き算も割り算も切り捨てが起きない |

## 定理の対応

- 論文:0 < p < 1、奇数 n ≥ 3 について、V_p(M_n) = ½ + (p/2)·ℙ(B_n − B_n′ ∈ {0,1})、かつ V_p(M_{n+2}) < V_p(M_n)。
- リーン(日本語訳):実数 p が 0 < p < 1、n が奇数で n ≥ 3 のとき、
  (i) ½ + (p/2)·probDiff01((n−1)/2, p) は guarSet p M_n の最大元である(V_p(M_n) が存在して、この値に等しい)。
  (ii) ある実数 w が guarSet p M_{n+2} の最大元で、w < ½ + (p/2)·probDiff01((n−1)/2, p)。
- 違い:なし。(ii) は「V_p(M_{n+2}) が存在して、(i) の値 = V_p(M_n) より小さい」と書いた。最大値は一つに決まるので、論文の文と同値(比較係も同値と判断)。

## 照合の記録

- 訳し戻しと比較を、定理1と同じく別のエージェントで行った。食い違いなし。比較係が「k−l が自然数の引き算なら食い違い」と注意したが、コードは整数の引き算で、訳し戻し係もそう読んでいる。
- 数値試験(リーンの定義を写した Python):
  - n = 3, 5、p = 1/10, 1/2, 9/10 で、公式の値と、定義から総当たりで計算した min_x(d* の正答率)が有理数として完全に一致。
  - Table 1 の V_p(M_n):n = 101 で 50.3, 51.3, 53.9, 61.7, 83.4、n = 1,000,001 で 50.0, 50.0, 50.0, 50.1, 50.4。論文の表と一致。
  - p = 0.3、n = 3,…,21 で公式の値が狭義減少。

---

# 定理2(b)の翻訳(2026-12-17 追加)

`Statements.lean` の末尾に `Theorem2b`、`conv3`、`LocalLimitTheorem`、`Theorem2b_given_LLT` を追加した。それより前の文(定理1、定理2(a))は1文字も変えていない。ただし冒頭に import を1行(`Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`、π と極限のため)足した。

## 前提に置いた既知の定理:局所極限定理

著者の指示(2026-12-17)で、局所極限定理は証明せず、文の前提に置いた。検証できるのは `Theorem2b_given_LLT`(「局所極限定理が成り立つならば定理2(b)が成り立つ」)である。

### 原文(`sources/` に保存)
- **Durrett, Probability: Theory and Examples, 第5版(2019年1月11日版)、Theorem 3.5.3(印刷 p.162)。** 仮定:X₁, X₂, … は独立同分布、EXᵢ = 0、EXᵢ² = σ² ∈ (0, ∞)、span h の格子分布(P(Xᵢ ∈ b + hℤ) = 1)。p_n(x) = P(S_n/√n = x)(x ∈ L_n = {(nb + hz)/√n : z ∈ ℤ})、n(x) = (2πσ²)^{−1/2} exp(−x²/2σ²) と置くと、n → ∞ で sup_{x∈L_n} |(n^{1/2}/h)·p_n(x) − n(x)| → 0。span は P(X ∈ b + hℤ) = 1 となる最大の h(同書 p.161)。
- **Szewczak–Weber, arXiv:2208.02700v2、Theorem 1.4(Gnedenko 1948、p.10)。** 独立同分布、μ = EX₁、σ² = Var(X₁) のとき、(1.9) sup_{N = v₀n + Dk} |σ√n P{S_n = N} − (D/√(2π)) e^{−(N−nμ)²/(2nσ²)}| = o(1) が成り立つための必要十分条件は、span D が maximal であること。

### リーンの前提 `LocalLimitTheorem`
0 < a, 0 < c, 0 < b, a + c + b = 1, b − a = 0 のとき、各整数 j について、m → ∞ で √(a+b)·√m·conv3 a c b m j → 1/√(2π)。conv3 a c b m j は、−1, 0, 1 を確率 a, c, b でとる独立同分布 m 個の和が j に等しい確率(漸化式で定義)。

### 原文から前提が出ること(私の推論。リーンでは検査していない)
- Xᵢ は −1, 0, 1 に値をとり、平均 b − a = 0、分散 σ² = a + b ∈ (0, ∞)。
- P(X = 0) > 0 かつ P(X = 1) > 0 なので、X を含む格子 b′ + h′ℤ は 0 と 1 を含み、h′ は 1 を割り切る。よって span は h = 1(b = 0 にとれる)。
- 整数 j について x = j/√m ∈ L_m なので、Durrett の定理から |√m·P(S_m = j) − (2πσ²)^{−1/2} e^{−j²/(2mσ²)}| → 0。指数部分は 1 に収束するので √m·P(S_m = j) → (2πσ²)^{−1/2}。両辺に σ = √(a+b) を掛けると前提の式になる。
- Gnedenko の定理(v₀ = 0、D = 1、μ = 0)でも同じ結論になる。
- 前提は、j ごとの収束に弱め、値を −1, 0, 1 に限ったもので、原文より強いことは主張していない。論文が使うのは a = b = p(1−p) の場合だけで、前提はそれより広い a = b ∈ (0, 1/2) を述べているが、これも原文の定理の特別な場合である。

## 定理の対応

- 論文:0 < p < 1 のとき、lim_{n→∞} √n (V_p(M_n) − ½) = √(p/(1−p))·1/√(2π)(n は奇数 n ≥ 3)。
- リーン(日本語訳):実数 p が 0 < p < 1 のとき、関数 V : ℕ → ℝ が存在して、(i) 奇数 n ≥ 3 ではすべて V(n) が guarSet p M_n の最大元(V_p(M_n) が存在して V(n) に等しい)、(ii) m → ∞ で √(2m+1)·(V(2m+1) − ½) → √(p/(1−p))·1/√(2π)。
- 違い:なし。奇数 n → ∞ を n = 2m+1, m → ∞ と書いた。V(1)(m = 0)は制約されないが、1項なので極限に影響しない(訳し戻し係と比較係の判断も同じ)。

## 照合の記録
- 訳し戻しと比較を別のエージェントで行った。定理2(b)本体は論文と同値。前提は、論文の証明が使う内容を過不足なく含む。
- 数値試験(Python):
  - conv3 について σ√m P(S_m = j) は、m = 4000 で 0.3989 付近になり、1/√(2π) ≈ 0.3989 に近づく。
  - √(2m+1)(V − ½) は、p = 0.1, 0.5, 0.9、m = 200000 でそれぞれ 0.13298, 0.39894, 1.19682。極限値 0.13298, 0.39894, 1.19683 と一致した。

## 命題1(独裁制)

論文の文: 「n ≥ 3 を奇数、0 < p < 1 とする。n 人の中立なルール f(匿名でもそうでなくてもよい)について V_p(f) ≤ (1+p)/2。ある固定した投票者 i が決める、すなわちすべての x で f(x) = x_i なら V_p(f) = (1+p)/2。」

Lean の文 `Proposition1`(日本語訳。訳し戻し係の訳を要約):
奇数 n ≥ 3、実数 0 < p < 1 について、
- (A) 値が [−1,1] に入り f(−x) = −f(x) を満たす任意の f について、guarSet(p,f) の最大値 v(= V_p(f))が存在し、v ≤ (1+p)/2。匿名性は仮定しない。
- (B) 任意の i について、(1+p)/2 は guarSet(p, dictator i) の最大値(V_p(dictator i) が存在し (1+p)/2 に等しい)。

読み方の決定:
1. V_p(f) の存在を文に含めた(段階1の規則。定理1と同じ書き方)。論文は max と書くだけで存在を証明していない。Lean の文は論文より強い。
2. 論文の「ある i について f(x)=x_i なら」を「すべての i について dictator i は」と書いた。同値。
3. dictator i が IsRule と Neutral を満たすことは文に入れていない(仮定でも主張でもない)。値は ±1 なので自明に満たす。

照合(2026-12-17): 訳し戻し係は Statements.lean の注釈を除いたコードだけから訳した。比較係は「本物の食い違いなし」と判定し、上の 1, 2 と、式 (1) を定義として置いた点(定理1と共通)、奇数性と n ≥ 3 が証明に不要な点を読み方の違いとして挙げた。
数値試験(Python で線形計画を解いたもの。Lean で評価したものではない): n=3 で p = 0.01, 0.1, 0.5, 0.9, 0.99 のとき V_p(dictator) = 0.505, 0.55, 0.75, 0.95, 0.995。論文の表1の Dictatorship 行(50.5, 55.0, 75.0, 95.0, 99.5 %)と一致。無作為な中立ルール 20 個ずつで V_p(f) ≤ (1+p)/2 を確認。n=5, p=0.5 の独裁で 0.75。

## 論文の .tex の修正(2026-12-17、著者の依頼)

著者の依頼で、/mnt/project-files/majority_is_most_predictable.tex のうち Lean の文と違う箇所だけを直した。修正前の版は `paper_backup/majority_is_most_predictable.orig.tex`。.md は変えていない。
1. Section 3:P(Y=y∣X=x) が投票者ごとの確率の積であることを明記(読み方1)。
2. Section 3:V_p(f,μ) と V_p(f) の最大値・最小値が存在すること、とその理由を追記(読み方2、命題1の読み方1)。
3. 定理1(a) の等号の条件:「M_n と全体で一致する、または −M_n と全体で一致する」と書き分けた(読み方3)。
4. 定理1の最後の文:V_p(M_n,μ) は「すべての symmetric な μ について」と明記(読み方4)。
5. 定理2(b) の証明:局所極限定理の出典 Durrett, PTE Version 5, Theorem 3.5.3 を明記し、文献表に追加(前提 `LocalLimitTheorem` の出典)。

## 命題2(代議制)

論文の文: n = 9、郡は投票者 1–3、4–6、7–9。f(x) = M_3(M_3(x_1,x_2,x_3), M_3(x_4,x_5,x_6), M_3(x_7,x_8,x_9))。(a) p = 0.9 なら f は多数決より予測しやすい:V_{0.9}(f) ≈ 0.849、V_{0.9}(M_9) ≈ 0.826。(b) p = 0.5 なら予測しにくい:V_{0.5}(f) ≤ 317/512、V_{0.5}(M_9) = 319/512。

Lean の文 `Proposition2`(訳し戻し係の訳の要約):
- (A1) V_{0.9}(f) が存在し、ちょうど 67897327/80000000(= 0.8487165875)。
- (A2) V_{0.9}(M_9) が存在し、ちょうど 825592343/1000000000(= 0.825592343)。
- (A3) 825592343/1000000000 < 67897327/80000000。
- (B1) V_{0.5}(f) が存在し、317/512 以下。
- (B2) V_{0.5}(M_9) が存在し、ちょうど 319/512。

読み方の決定:
1. (a) の ≈ を正確な値に置き換えた。67897327/80000000 は論文の証明 Step 1–2 にある値。825592343/1000000000 は定理2(a) の式(試行4回、p = 0.9)から計算した値で、論文には出てこない(論文は ≈0.8256)。
2. 投票者 1–9 を添字 0–8 にした。
3. (b) の「予測しにくい」は (B1) と (B2) から出る(317/512 < 319/512)。(a) と違い、比較を別に書いていない。

照合(2026-12-17): 訳し戻し係は注釈を除いたコードだけから訳した。比較係は本物の食い違いなしと判定し、825592343/1000000000 と 319/512 を定理2(a) の式から独自に計算して一致を確かめた。
数値試験(Python の有理数計算。Lean での計算ではない): μ を型 (1,2,2) の列 162 個の一様分布とすると V_{0.9}(f,μ) = 67897327/80000000。論文 Step 2 の予測 d で min_x accuracy = 67897327/80000000。μ を型 (1,2,2) と (0,2,2) の列 216 個の一様分布とすると V_{0.5}(f,μ) = 317/512。
6. 命題2(a)(2026-12-17、文の承認時に著者が了承): ≈0.849、≈0.826 に正確な値 67,897,327/80,000,000 と 825,592,343/1,000,000,000 を書き添えた。証明 Step 2 の V_{0.9}(M_9) ≈ 0.8256 にも正確な値を書き添えた。

### 命題2の証明の方法(STATUS.md にも記載)
有限の和は、整数に直した計算(`Paper/Prop2Comp.lean`)を Lean のカーネルが `decide +kernel` で評価した。`native_decide` は使っていない。上界は論文と同じく式 (3)(V_p(f) ≤ V_p(f,μ))と型 (1,2,2)、(1,2,2)+(0,2,2) 上の一様分布 μ を使った。下界は、論文 Step 2 の予測 d の値表(Python で作った3進数の表)を使い、512 通りすべての投票で正答率が 67,897,327/80,000,000 以上であることを計算で確かめた。d が論文の式 sgn(Σ w f P) と一致することは Lean では示していない(証明に不要なため)。

---

# 命題3の翻訳(2026-12-17 追加)

`Statements.lean` の末尾に `Phi`、`Proposition3a`、`fairVotes`、`Proposition3b`、`probDiffLe`、`BerryEsseen`、`Proposition3_given_BE` を追加した。冒頭の import に3行(`Mathlib.Probability.CDF`、`Mathlib.Probability.Distributions.Gaussian.Real`、`Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse`)を足した。それより前の文は1文字も変えていない。

## 前提に置いた既知の定理:ベリー・エシーンの不等式(非同分布版)
Mathlib(v4.37)にはない。中心極限定理(独立同分布版)は Mathlib にあるので、前提に置かない。
### 原文(`sources/tyurin_0912.0726_berry_esseen.txt`)
- Tyurin, "New estimates of the convergence rate in the Lyapunov theorem", arXiv:0912.0726v1(2009)。1ページ目: X_1,…,X_n は平均0の独立な確率変数、分散 σ_j²、絶対モーメント β_j が有限。σ² = Σσ_j²、ε_n = Σβ_j/σ³。2ページ目の不等式 (1): sup_x |P(S_n ≤ x) − P(N ≤ x)| ≤ C ε_n(S_n = (X_1+…+X_n)/σ、N は標準正規)。6ページ目の Theorem 7: (1) の定数 C は 0.5606 以下。
- 本文は β_j を「absolute moments」としか書いておらず、3次であることは要旨(「third absolute moments」)から読んだ。
- arXiv 版に掲載誌の記載はなく、査読版と同じ内容かは確認していない。
- Korolev–Shevtsova(arXiv:0912.2795)と Durrett PTE5 Theorem 3.4.17 は独立同分布版だけなので、この前提の根拠には使えない。
### リーンの前提 `BerryEsseen`
ある実数 C が存在して、すべての自然数 a, b(a+b > 0)、0 < p < 1、実数 z について、K ~ Bin(a,p)、L ~ Bin(b,p) が独立なとき |P(K − L ≤ z) − Φ((z − (a−b)p)/σ)| ≤ C·(a+b)p(1−p)((1−p)²+p²)/σ³、σ = √((a+b)p(1−p))。
### 原文から前提が出ること(私の推論。リーンでは検査していない。比較係も同じ結論)
X_j = R_j − p(j ≤ a)、X_j = −(R_j − p)(j > a)、R_j は独立なベルヌーイ(p)。平均0、σ_j² = p(1−p)、β_j = E|R_j − p|³ = p(1−p)((1−p)² + p²)。ΣX_j = K − L − (a−b)p なので、x = (z − (a−b)p)/σ とおくと {S_n ≤ x} = {K − L ≤ z}。(1) から前提が出る(C は a, b, p, z によらない)。

## 定理の対応
- 論文 (a): 定数 C があって、すべての奇数 n ≥ 3、p ∈ (0,1)、マージン t の x について |½(1 + M_n(x) E_p[d*(Y)∣X=x]) − Φ(t/√n·√(p/(1−p)))| ≤ C/√(np(1−p))。
- リーン `Proposition3a`: 同じ。t は |sumV x|。C は n, p, x より前に選ぶ。
- 論文 (b): 独立で公平な票のとき、すべての p ∈ (0,1) で lim V_p(M_n, μ_n) = ½ + arcsin(√p)/π。
- リーン `Proposition3b`: 0 < p < 1 について、V : ℕ → ℝ が存在し、奇数 n ≥ 3 では V(n) が V_p(M_n, μ_n)(predSet の最大値、存在も主張)、m → ∞ で V(2m+1) → ½ + arcsin(√p)/π。μ_n は {−1,1}^n 上の一様分布 1/2^n。
- 検証する文は `Proposition3_given_BE`: BerryEsseen → (Proposition3a ∧ Proposition3b)。

## 照合の記録
- 訳し戻し係(注釈を除いたコードだけ)と比較係(論文と原文3本)は別のエージェント。比較係の判定は「本物の食い違いなし」。読み方の違いは、ベリー・エシーンを前提に置いた点と、β_j を3次と読んだ点の2つ。
- 数値試験(Python、浮動小数点。リーンでの計算ではない):
  - (a): n = 3〜1001、p = 0.05〜0.9 で |正答率 − Φ(…)|·√(np(1−p)) の最大は 0.044。
  - 前提: いくつかの (a, b, p) で sup_z |…|/ε の最大は 0.399(Tyurin の C ≤ 0.5606 と矛盾しない)。
  - (b): p = 0.1、n = 1001 で V = 0.60231。極限値は 0.60242。

## 論文 .tex の修正(2026-12-17、2回目、著者の依頼「検証したことを論文に書く」)
修正前の版: `paper_backup/majority_is_most_predictable.before_lean_appendix.tex`
1. 序論の最後の段落に1文: 全定理・命題を Lean 4 で検証し、2つは確率論の古典的定理を前提に置いた(付録C)。
2. 付録C「Formal verification」を新設: 前提なしの結果と前提付きの結果、前提の出典(Durrett Thm 3.5.3、Tyurin 不等式(1)+Thm 7)、前提の特殊化は手で確認したこと、C の値に依存しないこと、標準の3公理・sorry なし・native_decide なし、nanoda による再検査、Lean 4.37.0 と Mathlib v4.37.0(b19a33d)、コードの置き場(仮の記号 [REPOSITORY URL])、Lean が検査しない範囲(文の対応、Section 2 の例、表1・図1の数値、付録B)。
3. 命題3(a)の証明のベリー・エシーンの箇所に Tyurin の引用を追加。
4. 生成AI利用の宣言に「Claude が Lean のコードを書き、著者が各結果の Lean の文を承認した」を追加。
5. 文献に de Moura & Ullrich (2021)、The mathlib Community (2020)、Tyurin (2009) を追加。

## 論文 .tex の修正(2026-12-17、3回目、著者の依頼)
修正前の版: `paper_backup/majority_is_most_predictable.before_dictatorship_wording.tex`
1. 命題1の後半「If one fixed voter decides, that is, $f(x)=x_i$ for some $i$ and all $x$」を「If $f$ is a dictatorship, that is, $f(x)=x_i$ for some voter $i$ and all $x$」に変更。式は同じなので Lean の文は変更なし。iff にしなかった理由: $f(x)=-x_i$ も中立で $V_p=(1+p)/2$ になる。
2. (同日、4回目、著者の依頼)命題1の文を「Every neutral rule $f$ for $n$ voters satisfies $V_p(f)\leq(1+p)/2$. Equality holds if $f$ is a dictatorship, that is, if $f(x)=x_i$ for some voter $i$ and all $x$.」に変更。「anonymous or not」を削除(「every neutral rule」で足りるため)。数学的内容と Lean の文は変更なし。修正前: `paper_backup/majority_is_most_predictable.before_prop1_rewrite.tex`

- 2026-12-17: 序論と付録C の "a classical theorem of probability" を改め、前提に置いた定理を名指しした(定理2(b): 格子分布の局所極限定理、命題3: 非同分布のベリー・エシーン不等式)。元の版は paper_backup/majority_is_most_predictable.before_assumption_naming.tex。

- 2026-12-17: スライドでの議論を本文に反映(ユーザー依頼)。序論の動機を世論調査・出口調査に変更、景気の例を具体化、第2節の例に「奇数ルール」と 2/3・1/3〜1 の数値を追加、第3節を段落見出しつきで書き直し(分布 μ の定義と独立・非独立の例、ルールの4例、予想 d の解釈、μ を知る/知らない予測者の例、Mossel との関係)、E_p と E_{p,μ} を定義の箇所で和として書き下し、定理1・2の意味と定理2(a) の確率の和による書き下しを追加、結論を読者別に書き直し、付録の範囲のない和(Σ_{k≥0})に範囲を明記、付録Bの「everyone」を「every voter」に。定理・命題の数学的内容は変えていない。元の版は paper_backup/majority_is_most_predictable.before_rewrite_sums.tex。

- 2026-12-17: 第3節に2人の予測者の評価の仕方(平均とマクシミン)をアンダーブレースつきで説明、第4節の Mossel との比較を詳しくした(分布の仮定は弱い、有限 n で厳密、V_p(f) は新しい、ルールの範囲は狭い、どちらも事前の偏りなしを要する)。'knows nothing about' を 'has no belief about' に統一。元の版は paper_backup/majority_is_most_predictable.before_maxmin_mossel.tex。

- 2026-12-17: 定理2(a) の式の説明を3段階に書き直した(d* のワーストケースは1票差、d* より良い予想はない、脇に置いた1票の計算)。元の版は paper_backup/majority_is_most_predictable.before_thm2_explain.tex。

## 命題3(a)の系(2026-12-17、著者の依頼)
- 論文: 命題3の直後に Corollary 1(cor:margin)を追加。p を固定し、奇数 n ごとの票の組 x_n の票差 t_n について、(a) t_n/√n→c なら正答率→Φ(c√(p/(1−p)))、(b) t_n/√n→∞ なら→1、(c) t_n/√n→0 なら→½。証明は付録の命題3(a)の証明の直後。元の版は paper_backup/majority_is_most_predictable.before_corollary.tex。
- Lean: `Corollary3`、検証する文は `Corollary3_given_BE : BerryEsseen → Corollary3`。
- 読み方: 列は m∈ℕ で添字づけ、x_m ∈ Votes(2m+1)。m=0(n=1)も含むが極限には影響しない。c は任意の実数(c<0 なら仮定が成り立たず空)。(c) は (a) の c=0 と同じだが論文に合わせて別に書いた。
- 訳し戻し(別のエージェント、コメントなしのコードから): 上の読み方と一致。2026-12-17 16:21 UTC に著者が承認。
- 2026-12-17: 序論と付録C に系(Corollary 1)の検証を追記(前提はベリー・エシーン)。
