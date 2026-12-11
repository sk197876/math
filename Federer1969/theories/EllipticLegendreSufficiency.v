(** Federer (1969), 5.2.3, p. 534: the converse of the
    Legendre necessity. For a constant symmetric form A on
    Hom(R^m,R^k), the rank-one (Legendre–Hadamard) bound
    c|v|^2|y|^2 <= A(v.y, v.y) with c > 0 implies Federer's
    integrated strong ellipticity bound with the same c.
    Federer refers to a Fourier argument outside the book
    (the bracketed remark on p. 534). The proof here avoids
    Plancherel: the kernels prod_i ((1+cos(t_i/L))/2)^N are
    finite cosine sums with nonnegative weights; integration
    by parts (4.1.1, p. 346) makes the Fourier moments of the
    gradient rank-one; the kernel fields converge to the
    gradient on its support. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import Hom TensorUP Bilinear BilinearNegation
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  CoordinateProjection EuclideanHomInnerCharts EuclideanRankOneInner
  InnerProductUP InnerNorm InnerNormInequalities InnerMetric
  HilbertFormCompactness RealNormUP NormBoundedBilinearUP CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureIntegralUP SummableRealFunctionUP
  SummableRealArithmetic LatticeL1ApproximationLaws EllipticGradientTestBound
  RealTrigonometryUP CircularTrigonometryUP CircularTrigonometrySealed
  SymmetricForms EllipticSystemForms EllipticTestGradient EllipticCompactEnergy
  EllipticRankOneBounds EllipticLegendreNecessity RealSubsetIntegralGraph
  EllipticLegendreCosineSums EllipticLegendreFourierPairing
  EllipticLegendreKernelPairing EllipticLegendreConcentration
  EllipticLegendreEnergyBound EllipticLegendreTestBounds
  EllipticLegendreCutoffs.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Coordinates.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation NX := (inner_norm hX).

(** Source for [legendre_coordinate_le_norm]: a coordinate
    is at most the Euclidean norm, Federer 1.7.1, p. 28. *)
Lemma legendre_coordinate_le_norm (t : X) (i : 'I_m) : `|t i| <= NX t.
Proof.
have h := inner_cauchy hX t (@coordinate_basis R m i).
rewrite euclidean_inner_basis in h.
have hn : NX (@coordinate_basis R m i) = 1.
  apply: (inner_norm_value hX ler01).
  by rewrite expr1n euclidean_inner_basis /coordinate_basis ffunE eqxx.
by rewrite hn mulr1 in h.
Qed.

(** Source for [legendre_coordinate_large]: a vector of
    norm at least delta has a coordinate of absolute value
    at least delta/(m+1), Federer 1.7.1, p. 28. *)
Lemma legendre_coordinate_large (t : X) (del : R) :
  0 < del -> del <= NX t -> exists i, del / (m.+1)%:R <= `|t i|.
Proof.
move=> hd ht.
pose a := del / (m.+1)%:R.
have hm1 : 0 < (m.+1)%:R :> R by rewrite ltr0n.
have ha : 0 < a by rewrite divr_gt0.
case: (pselect (exists i, a <= `|t i|))=> // hno; exfalso.
have hall i : `|t i| < a.
  by rewrite ltNge; apply/negP=> h; apply: hno; exists i.
have hsq : NX t ^+ 2 <= m%:R * (a * a).
  rewrite (inner_norm_sqr hX) /euclidean_inner_product.
  have -> : m%:R * (a * a) = \sum_(i < m) a * a.
    by rewrite sumr_const card_ord mulr_natl.
  apply: ler_sum=> i _.
  have h1 := hall i.
  have h0 := normr_ge0 (t i).
  have -> : t i * t i = `|t i| * `|t i|.
    by rewrite -normrM ger0_norm // -expr2 sqr_ge0.
  by apply: ler_pM; [exact: h0|exact: h0|exact: ltW|exact: ltW].
have hdel : (m.+1)%:R * a = del by rewrite /a mulrC divfK ?gt_eqF.
have hm0 : 0 <= m%:R :> R by rewrite ler0n.
have hmS : (m.+1)%:R = m%:R + 1 :> R by rewrite -addn1 natrD.
have hNt := inner_norm_nonnegative hX t.
rewrite hmS in hdel hm1.
nra.
Qed.
End Coordinates.

Section Sufficiency.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm hH).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NR := (fun t : R^o => `|t|).
Local Notation T := (inner_metric_space hX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation C := (@CircularTrigonometry.cosine R).
Local Notation p := (@CircularTrigonometry.half_period R).
Local Notation hb := (circular_trig_basic (@CircularTrigonometry.laws R)).
Local Notation r1 := (@euclidean_rank_one_hom R m k).

Section Defect.
Variable theta : X -> Y.
Hypothesis hTest : is_elliptic_system_test setT theta.
Local Notation D := (@current_map_differential R m k setT theta).

(** Source for [legendre_gradient_support_radius]: the
    gradient of a test vanishes outside a ball, Federer 4.1.1,
    pp. 344–345, used in 5.2.3, p. 534. *)
Lemma legendre_gradient_support_radius :
  exists R0 : R, 0 < R0 /\ forall x, D x <> 0 -> NX x <= R0.
Proof.
have [_ [K0 [hK0 [_ hOff]]]] := hTest.
have hDOff := @elliptic_test_gradient_support R m k theta K0 hK0 hOff.
have [R0 [hR0 hK0R]] := legendre_compact_radius hK0.
exists R0; split=> // x hx; apply: hK0R.
by apply: contrapT=> hn; apply: hx; exact: hDOff.
Qed.

(** Source for [legendre_hadamard_energy_nonneg]: a bounded
    bilinear form d on Hom(R^m,R^k) that is nonnegative on
    the rank-one maps has nonnegative energy
    int d(D theta, D theta) on every test theta. This is the
    Fourier argument behind the converse in Federer 5.2.3,
    p. 534, carried out with the cosine-sum kernels of
    [legendre_kernel_cosine_sum] instead of Plancherel's
    theorem. *)
Theorem legendre_hadamard_energy_nonneg (d : H -> H -> R^o) (E : R) :
  norm_bounded_bilinear N N NR d ->
  (forall (v : X) (y : Y), 0 <= d (r1 v y) (r1 v y)) ->
  is_measure_integral mu
    (real_total_integrand (fun x : T => d (D x) (D x))) E%:E ->
  0 <= E.
Proof.
move=> [hd [Md [hMd0 hMd]]] hr hE.
have hMd' u v : `|d u v| <= Md * N u * N v by rewrite -mulrA; exact: hMd.
pose hm := euclidean_lebesgue_is_measure R m.
have [sg [ta hMom]] := legendre_fourier_moments hTest.
have [M [hM0 hM]] := legendre_gradient_bound hTest.
have [Lam hLam] := legendre_gradient_integral hTest.
have hLam0 : 0 <= Lam.
  apply: (elliptic_total_integral_le hm
    (@real_total_zero_integral R T mu hm) hLam)=> x.
  exact: inner_norm_nonnegative.
have [R0 [hR0 hSupp]] := legendre_gradient_support_radius.
have h2R : 0 < 2 * R0 by rewrite mulr_gt0.
have h23 : 2 * R0 < 3 * R0 by lra.
have [psi [hpsi01 hpsiOne hpsiSupp [Psi [hPsi0 hPsi]] hpsiI]] :=
  @legendre_cutoff R m (2 * R0) (3 * R0) h2R h23.
have hp := real_trigonometry_pi_positive hb.
pose L := 3 * R0 / p.
have hL : 0 < L by rewrite /L divr_gt0 // mulr_gt0.
have hLp : L * p = 3 * R0 by rewrite /L divfK // gt_eqF.
pose K := 2 * Md * Lam.
have hK : 0 <= K by rewrite /K !mulr_ge0.
suff hEps eps : 0 < eps -> - (K * eps) <= E.
  apply/ler_addgt0Pr=> e he.
  have hK1 : 0 < K + 1 by lra.
  have := hEps (e / (K + 1)) (divr_gt0 he hK1).
  have : K * (e / (K + 1)) <= e by rewrite mulrA ler_pdivrMr //; nra.
  lra.
move=> he.
have [del [hdel hUnif]] := legendre_gradient_uniform hTest he.
have hm1 : 0 < (m.+1)%:R :> R by rewrite ltr0n.
pose a := Num.min (del / (m.+1)%:R) R0.
have ha : 0 < a by rewrite lt_min divr_gt0 // hR0.
have haD : a <= del / (m.+1)%:R by rewrite ge_min lexx.
have haR : a <= R0 by rewrite ge_min lexx orbT.
have haL : a <= L * p by rewrite hLp; lra.
have [eta [heta hetaa hgap]] := @legendre_kernel_gap R m L a hL ha haL.
pose q := (1 + C (a / L)) / 2.
pose r := ((1 + C (eta / L)) / 2) ^+ m.
change (is_true (q < r)) in hgap.
have hq0 : 0 <= q by have /andP [] := legendre_kernel_factor_bounds (a / L).
have hr0 : 0 < r by exact: le_lt_trans hq0 hgap.
have heta2 : 0 < eta / 2 by rewrite divr_gt0.
have heta2' : eta / 2 < eta by lra.
have [phi [hphi01 _ hphiSupp [Phi [hPhi0 hPhi]] _]] :=
  @legendre_cutoff R m (eta / 2) eta heta2 heta2'.
have hden : 0 < 2 * M * Psi + 1.
  by have := mulr_ge0 (mulr_ge0 (ler0n R 2) hM0) (ltW hPsi0); lra.
pose c1 := eps * Phi / (2 * M * Psi + 1).
have hc1 : 0 < c1 by rewrite /c1 divr_gt0 // mulr_gt0.
have hqr0 : 0 <= q / r by rewrite divr_ge0 // ltW.
have hqr1 : q / r < 1 by rewrite ltr_pdivrMr // mul1r.
have [n hn] := legendre_geometric_small hqr0 hqr1 hc1.
pose s := @legendre_kernel_weights R m L n.
have [hsw hsE] := @legendre_kernel_cosine_sum R m L n.
have [iota hiota] := hpsiI s.
have hetaLp : eta <= L * p by lra.
have hiotaL : r ^+ n * Phi <= iota.
  have h1 := real_total_integral_scale hm (r ^+ n) hPhi.
  apply: (elliptic_total_integral_le hm h1 hiota)=> t.
  rewrite -hsE.
  have [hp0 _] := andP (hpsi01 t).
  have [h0|hnz] := eqVneq (phi t) 0.
    by rewrite h0 mulr0; apply: mulr_ge0; first exact: legendre_kernel_ge0.
  have hNt : NX t < eta by apply: hphiSupp; exact/eqP.
  have hNt0 := inner_norm_nonnegative hX t.
  have hpsi1 : psi t = 1 by apply: hpsiOne; lra.
  rewrite hpsi1 mulr1.
  have hlow := @legendre_kernel_lower R m L n eta t hL (ltW heta) hetaLp
    (fun i => le_trans (legendre_coordinate_le_norm t i) (ltW hNt)).
  apply: le_trans hlow.
  rewrite -[Z in _ <= Z]mulr1; apply: ler_wpM2l.
    exact: exprn_ge0 (ltW hr0).
  by have /andP [] := hphi01 t.
have hiota0 : 0 < iota.
  exact: lt_le_trans (mulr_gt0 (exprn_gt0 n hr0) hPhi0) hiotaL.
pose c0 := 2 * M * q ^+ n.
have hqn0 : 0 <= q ^+ n := exprn_ge0 n hq0.
have hc0 : 0 <= c0 by rewrite /c0 !mulr_ge0 // ler0n.
have hc0Psi : c0 * Psi <= eps * iota.
  have hqn : q ^+ n <= c1 * r ^+ n.
    have hrn := exprn_gt0 n hr0.
    by rewrite expr_div_n ltr_pdivrMr // in hn; exact: ltW.
  have hc1E : c1 * (2 * M * Psi + 1) = eps * Phi.
    by rewrite /c1 divfK // gt_eqF.
  have h2 := ler_wpM2l (ltW hden) hqn.
  have h3 : (2 * M * Psi + 1) * (c1 * r ^+ n) = eps * (r ^+ n * Phi).
    by rewrite mulrA (mulrC _ c1) hc1E; ring.
  have h4 := ler_wpM2l (ltW he) hiotaL.
  rewrite h3 in h2.
  rewrite /c0; nra.
have hApprox x : D x <> 0 ->
    N (legendre_kernel_field sg ta s x - iota *: D x) <=
    eps * iota + c0 * Psi.
  move=> hx.
  have hNx := hSupp x hx.
  apply: (@legendre_kernel_approximation R m k theta sg ta hMom s psi x
    iota Psi eps c0 hiota hPsi).
  - move=> y hy; apply: hpsiOne.
    have hNy := hSupp y hy.
    apply: le_trans (inner_norm_triangle hX x (- y)) _.
    rewrite (inner_normN hX); lra.
  - by move=> t; rewrite -hsE; exact: legendre_kernel_ge0.
  - by move=> t; have /andP [] := hpsi01 t.
  - exact: ltW he.
  - exact: hc0.
  move=> y; rewrite -hsE.
  have hk0 := legendre_kernel_ge0 L n (x - y).
  have [hp0 hp1] := andP (hpsi01 (x - y)).
  have hkp := mulr_ge0 hk0 hp0.
  have hND : N (D y - D x) <= 2 * M.
    apply: le_trans (inner_norm_triangle hH (D y) (- D x)) _.
    by rewrite (inner_normN hH); have := hM y; have := hM x; lra.
  have hN0 := inner_norm_nonnegative hH (D y - D x).
  have hcp := mulr_ge0 hc0 hp0.
  case: (ltP (NX (x - y)) del)=> hxy.
    have hU := hUnif x y hx hxy.
    have := ler_wpM2l hkp hU; nra.
  have [hpz|hpnz] := eqVneq (psi (x - y)) 0.
    by rewrite hpz !(mulr0, mul0r, addr0).
  have hNt : NX (x - y) < 3 * R0 by apply: hpsiSupp; exact/eqP.
  have [i hi] := legendre_coordinate_large hdel hxy.
  have hai : a <= `|(x - y) i| by exact: le_trans haD hi.
  have hip : `|(x - y) i| <= L * p.
    by rewrite hLp; exact: le_trans (legendre_coordinate_le_norm _ i) (ltW hNt).
  have hkq := legendre_kernel_upper n hL (ltW ha) hai hip.
  change (is_true (legendre_kernel L n (x - y) <= q ^+ n)) in hkq.
  have h1 := ler_wpM2l hkp hND.
  have h2 := ler_wpM2r hp0 hkq.
  have h3 := ler_wpM2r (mulr_ge0 (ler0n R 2) hM0) h2.
  have h4 := mulr_ge0 (ltW he) hkp.
  have hE3 : q ^+ n * psi (x - y) * (2 * M) = c0 * psi (x - y).
    by rewrite /c0; ring.
  rewrite hE3 in h3.
  lra.
have hlow := @legendre_energy_lower R m k theta sg ta hMom d hd Md s E Lam
  iota (eps * iota + c0 * Psi) hMd' hr hsw hE hLam hMd0
  (addr_ge0 (mulr_ge0 (ltW he) (ltW hiota0)) (mulr_ge0 hc0 (ltW hPsi0)))
  hApprox.
rewrite -(ler_pM2l hiota0).
have hc2 : eps * iota + c0 * Psi <= 2 * eps * iota by lra.
have h5 := ler_wpM2l (mulr_ge0 hMd0 hLam0) hc2.
rewrite /K; nra.
Qed.
End Defect.

(** Source for [legendre_defect_bounded]: for a constant
    form A and c in R, the defect A - c Q is a bounded
    bilinear form, Federer 5.2.3, p. 534, with 1.7.9. *)
Lemma legendre_defect_bounded (A : S_m H R^o 2) (c : R) :
  norm_bounded_bilinear N N NR
    (fun u v => elliptic_form_value A u v - c * Q u v).
Proof.
have hA := elliptic_form_symmetric_bilinear A.
have hQ := inner_bilinear hH.
split.
  split.
  - move=> y l x z.
    rewrite (bilDl hA.1) (bilZl hA.1) (bilDl hQ) (bilZl hQ).
    change (l * elliptic_form_value A x y + elliptic_form_value A z y -
        c * (l * Q x y + Q z y) =
      l * (elliptic_form_value A x y - c * Q x y) +
        (elliptic_form_value A z y - c * Q z y)); ring.
  - move=> y l x z.
    rewrite (bilDr hA.1) (bilZr hA.1) (bilDr hQ) (bilZr hQ).
    change (l * elliptic_form_value A y x + elliptic_form_value A y z -
        c * (l * Q y x + Q y z) =
      l * (elliptic_form_value A y x - c * Q y x) +
        (elliptic_form_value A y z - c * Q y z)); ring.
have [_ [M [hM hBound]]] := elliptic_constant_form_bilinear_bound A.
exists (M + `|c|); split; first exact: addr_ge0 hM (normr_ge0 c).
move=> u v; apply: le_trans (ler_normB _ _) _.
rewrite normrM.
have hC := ler_wpM2l (normr_ge0 c) (inner_cauchy hH u v).
have hAdd := lerD (hBound u v) hC.
nra.
Qed.

(** Source for [elliptic_legendre_hadamard_sufficiency]:
    the converse stated in brackets in Federer 5.2.3, p. 534.
    If c > 0 and the constant form A satisfies the rank-one
    (Legendre–Hadamard) inequality with constant c, then c
    is a strong ellipticity bound for A. The covector xi of
    Federer is represented by the vector v, and
    Hom(R^m,R^(n-m)) by Hom(R^m,R^k). *)
Theorem elliptic_legendre_hadamard_sufficiency (A : S_m H R^o 2) (c : R) :
  0 < c ->
  (forall (v : X) (y : Y),
    c * NX v ^+ 2 * NY y ^+ 2 <=
    elliptic_form_value A (r1 v y) (r1 v y)) ->
  is_strong_ellipticity_bound A c.
Proof.
move=> hc hLH; split=> // theta hTest D.
have [b [s [hb hs]]] := elliptic_compact_constant_energy A hTest.
exists b, s; split=> //; split=> //.
pose hm := euclidean_lebesgue_is_measure R m.
pose u := fun x : T => elliptic_form_value A (D x) (D x).
pose w := fun x : T => N (D x) ^+ 2.
have hbT := (@real_subset_integral_total R T mu setT u u b%:E
  (fun _ _ => erefl _) (fun _ h => False_rect _ (h Logic.I))).1 hb.
have hsT := (@real_subset_integral_total R T mu setT w w s%:E
  (fun _ _ => erefl _) (fun _ h => False_rect _ (h Logic.I))).1 hs.
have hdE := real_total_integral_subtract hm hbT
  (real_total_integral_scale hm c hsT).
pose d := fun u v => elliptic_form_value A u v - c * Q u v.
have hEq : (fun x : T => u x - c * w x) = (fun x : T => d (D x) (D x)).
  by apply: funext=> x; rewrite /u /w /d inner_norm_sqr.
rewrite hEq in hdE.
have hr (v : X) (y : Y) : 0 <= d (r1 v y) (r1 v y).
  rewrite /d -(inner_norm_sqr hH) elliptic_rank_one_norm_squared subr_ge0 mulrA.
  exact: hLH.
have := legendre_hadamard_energy_nonneg hTest (legendre_defect_bounded A c)
  hr hdE.
by rewrite subr_ge0.
Qed.

(** Source for [elliptic_legendre_hadamard_equivalence]:
    Federer 5.2.3, p. 534. A constant c is a strong
    ellipticity bound for A if and only if c > 0 and A
    satisfies the rank-one inequality with constant c; the
    forward direction is [elliptic_legendre_necessity]. *)
Theorem elliptic_legendre_hadamard_equivalence (A : S_m H R^o 2) (c : R) :
  is_strong_ellipticity_bound A c <->
  0 < c /\ forall (v : X) (y : Y),
    c * NX v ^+ 2 * NY y ^+ 2 <= elliptic_form_value A (r1 v y) (r1 v y).
Proof.
split=> [hS|[hc hLH]]; last exact: elliptic_legendre_hadamard_sufficiency.
by split=> [|v y]; [exact: hS.1|exact: elliptic_legendre_necessity hS v y].
Qed.

(** Source for [elliptic_strongly_elliptic_legendre_hadamard]:
    Federer 5.2.3, p. 534. A constant form is strongly
    elliptic if and only if it satisfies the rank-one
    inequality with some positive constant. *)
Theorem elliptic_strongly_elliptic_legendre_hadamard (A : S_m H R^o 2) :
  is_strongly_elliptic_form A <->
  exists c : R, 0 < c /\ forall (v : X) (y : Y),
    c * NX v ^+ 2 * NY y ^+ 2 <= elliptic_form_value A (r1 v y) (r1 v y).
Proof.
split=> [[c hS]|[c hc]]; exists c; exact/elliptic_legendre_hadamard_equivalence.
Qed.
End Sufficiency.
