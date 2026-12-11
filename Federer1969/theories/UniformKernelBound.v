(** Federer (1969), 5.2.13, p. 551: the uniform bound for the kernel H
    of 5.2.11(b), p. 548. Federer obtains the finite number
      K = sup { int_{S^(m-1)} ||D^p E|| dH^(m-1) : p = 1, 2, 3 },
    the supremum taken over all strongly elliptic forms Y with
    ellipticity bound c and ||Y|| <= M, "analysing the constructions in
    5.2.11 and 5.2.9". We argue by compactness instead. The coefficients
    of such forms lie in the compact set
      C = { a in R^P : |a| <= P M, a has the rank-one bound c }
    (UniformEllipticCoefficients.v), which is contained in the open set
    of coefficient families with a positive rank-one bound. By 5.2.9
    with the coefficients as parameters (UniformSphereKernel.v), the
    map (a, x) |-> H^a_v(x) is of class infinity on that open set times
    R^m ~ {0}, so each of its partial derivatives with respect to x is
    bounded on the compact set C x S^(m-1) (UniformKernelPartials.v).
    Since D^p E is a fixed linear combination of partial derivatives
    of H of order m + p + 1 or m + p, this gives the bound of 5.2.13
    for every order, uniformly in Y. The endpoint
    [federer_5_2_13_kernel_bound_H] states the bound for the iterated
    directional derivatives (3.1.11, p. 223) of x |-> H_v(x) on
    S^(m-1); [federer_5_2_13_kernel_bound_H_family] gives one constant
    for finitely many direction sequences and all basis vectors v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology normedtype ring lra.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  InnerProductUP InnerNormInequalities EuclideanInnerProduct
  CoordinateProjection InnerNorm
  InnerMetric HilbertFormCompactness FiniteCoordinates RealNormUP NormMetric
  RealMetricBackground NormDifferentialUP NormRegularity LinearBasis
  FiniteNormMetricPolish FiniteNormMetricCompactness InnerNormDifferential
  NormIteratedDirectionalUP EuclideanCoordinateMetric EuclideanRankOneInner
  EuclideanHomInnerCharts SymmetricForms SymmetricOperatorNorm
  EllipticSystemForms EllipticLegendreNecessity SphereIntegralProfile
  SphereIntegralBlock SphereIntegralParametric SphereIntegralKernel
  CovariantMeasureOpenMeasurability EllipticSymbolOperator
  EllipticSymbolInverse EllipticKernelProfile EllipticKernelH
  UniformSphereKernel UniformEllipticCoefficients UniformKernelPartials.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FormCoefficients.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation P := #|{: 'I_m * 'I_m * 'I_k * 'I_k}|.
Local Notation Ac := (R_n R #|{: 'I_m * 'I_m * 'I_k * 'I_k}|).
Local Notation e := (@coordinate_basis R m).
Local Notation v := (@coordinate_basis R k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NA := (inner_norm (@euclidean_inner_productP R P)).
Local Notation r1 := (@euclidean_rank_one_hom R m k).

(** Source for [coefficients_of_form]: Federer 5.2.11, p. 547, the
    coefficients Y_(i,j;i',l) = Y(X_i v_j, X_i' v_l) of the form Y,
    as a point of R^P. *)
Definition coefficients_of_form (A : S_m H R^o 2) : Ac :=
  [ffun p => elliptic_coefficient A (enum_val p).1.1.1 (enum_val p).1.2
    (enum_val p).1.1.2 (enum_val p).2].

(** Source for [coefficients_of_form_symbol]: Federer 5.2.11, p. 547:
    the symbol of the coefficients of Y is the symbol S_u of Y. *)
Lemma coefficients_of_form_symbol (A : S_m H R^o 2) (u : X) (y : Y) :
  coefficient_symbol (coefficients_of_form A) u y = elliptic_symbol A u y.
Proof.
rewrite /elliptic_symbol /elliptic_symbol_core.
have -> : \sum_(i < m) \sum_(j < k) \sum_(i' < m) \sum_(l < k)
    (elliptic_coefficient A i j i' l * dotY ((u i * u i') *: y) (v j)) *:
      v l =
  \sum_(i < m) \sum_(i' < m) \sum_(j < k) \sum_(l < k)
    (elliptic_coefficient A i j i' l * dotY ((u i * u i') *: y) (v j)) *:
      v l.
  by apply: eq_bigr=> i _; rewrite exchange_big.
rewrite !pair_bigA /coefficient_symbol; apply: eq_bigr=> t _ /=.
rewrite ffunE enum_rankK (bilZl (inner_bilinear hY)) scalar_scaleE.
by congr (_ *: _); ring.
Qed.

(** Source for [coefficients_of_form_inv]: Federer 5.2.11, p. 548: the
    chosen inverses agree. *)
Lemma coefficients_of_form_inv (A : S_m H R^o 2) (u : X) :
  coefficient_symbol_inv (coefficients_of_form A) u = elliptic_symbol_inv A u.
Proof.
have hS : coefficient_symbol (coefficients_of_form A) u = elliptic_symbol A u.
  by apply: funext=> y; exact: coefficients_of_form_symbol.
by rewrite /coefficient_symbol_inv /elliptic_symbol_inv hS.
Qed.

(** Source for [coefficients_of_form_rank_one]: Federer 5.2.3, p. 538,
    and 5.2.11, p. 547: if Y is strongly elliptic with ellipticity
    bound c, its coefficients have the rank-one bound c. *)
Lemma coefficients_of_form_rank_one (A : S_m H R^o 2) (c : R) :
  is_strong_ellipticity_bound A c ->
  coefficient_rank_one_bound (coefficients_of_form A) c.
Proof.
move=> hc u y.
rewrite coefficients_of_form_symbol elliptic_symbol_pairing.
exact: elliptic_legendre_necessity hc u y.
Qed.

(** Source for [coefficients_of_form_norm]: Federer 1.10.5, p. 47, and
    5.2.11, p. 547: |Y_(i,j;i',l)| <= ||Y||, hence the coefficients of a
    form with ||Y|| <= M have norm at most P M. *)
Lemma coefficients_of_form_norm (A : S_m H R^o 2) (M : R) :
  (symmetric_operator_norm (inner_norm_real_norm hH).1
    (fun r : R^o => (`|r|)%R) A <= M%:E)%E ->
  NA (coefficients_of_form A) <= P%:R * M.
Proof.
move=> hM.
apply: le_trans (euclidean_norm_coordinate_sum _) _.
have -> : P%:R * M = \sum_(p < P) M.
  by rewrite sumr_const card_ord mulr_natl.
apply: ler_sum=> p _; rewrite ffunE.
have h := elliptic_form_value_bound hM
  (r1 (e (enum_val p).1.1.1) (v (enum_val p).1.2))
  (r1 (e (enum_val p).1.1.2) (v (enum_val p).2)).
by rewrite !rank_one_norm !coordinate_basis_inner_norm !mulr1 in h.
Qed.
End FormCoefficients.

Section RealContinuity.
Variable R : realType.
Variable n : nat.
Local Notation E := (R_n R n).
Local Notation NE := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNE := (inner_norm_real_norm (@euclidean_inner_productP R n)).

(** Source for [lipschitz_real_continuous]: a real function on R^n
    with |g(z) - g(w)| <= L |z - w| is continuous, Federer 2.2.7,
    p. 64. *)
Lemma lipschitz_real_continuous (g : E -> R) (L : R) : 0 <= L ->
  (forall z w, `|g z - g w| <= L * NE (z - w)) ->
  continuous (g : real_norm_metric_space hNE -> real_line_metric R).
Proof.
move=> hL hg x W hW.
have [eps he hball] := proj1 (metricType_numDomainType.nbhs_mdistP
  (g x : real_line_metric R) W) hW.
have hL1 : 0 < L + 1 by rewrite ltr_wpDl.
apply: (proj2 (metricType_numDomainType.nbhs_mdistP
  (x : real_norm_metric_space hNE) _)).
have hd : 0 < eps / (L + 1) by rewrite divr_gt0.
exists (eps / (L + 1))=> // y hy; apply: hball.
change (is_true (NE (x - y) < eps / (L + 1))) in hy.
change (is_true (`|g x - g y| < eps)).
apply: le_lt_trans (hg x y) _.
have hN := inner_norm_nonnegative (@euclidean_inner_productP R n) (x - y).
have hL' : L <= L + 1 by rewrite lerDl.
apply: le_lt_trans (ler_wpM2r hN hL') _.
by rewrite mulrC -ltr_pdivlMr.
Qed.
End RealContinuity.

Section UniformKernel.
Variable R : realType.
Variables n k : nat.
Local Notation m := n.+1.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation P := #|{: 'I_m * 'I_m * 'I_k * 'I_k}|.
Local Notation Ac := (R_n R #|{: 'I_m * 'I_m * 'I_k * 'I_k}|).
Local Notation Z := (R_n R (P + m)).
Local Notation e := (@coordinate_basis R m).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation NA := (inner_norm (@euclidean_inner_productP R P)).
Local Notation hNA := (inner_norm_real_norm (@euclidean_inner_productP R P)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R (P + m))).
Local Notation hNZ :=
  (inner_norm_real_norm (@euclidean_inner_productP R (P + m))).
Local Notation pr := (@block_pair R P m).
Local Notation pr1 := (@block_first R P m).
Local Notation pr2 := (@block_last R P m).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation Dom := (@block_domain R P m (@coefficient_elliptic R m k)).

(** Source for [uniform_kernel_integrand]: Federer 5.2.11, p. 548,
    the map (a, u) |-> (S^a_u)^(-1)(v). *)
Definition uniform_kernel_integrand (w : Y) (z : Z) : Y :=
  coefficient_symbol_inv (pr1 z) (pr2 z) w.

(** Source for [uniform_kernel]: Federer 5.2.11, p. 548, the kernel
      H^a_v(x) = int_{S^(m-1)} G(x . u) (S^a_u)^(-1)(v) dH^(m-1) u
    as a function of (a, x) in R^P x R^m. *)
Definition uniform_kernel (odd : bool) (w : Y) : Z -> Y :=
  parametric_sphere_kernel hNY (elliptic_kernel_profile odd 0)
    (uniform_kernel_integrand w).

(** Source for [uniform_kernel_profile]: Federer 5.2.11, p. 548, G is
    the profile of 5.2.9 with lambda = 3, alpha = 1/6, beta = 0 (m odd)
    or lambda = 2, alpha = -3/4, beta = 1/2 (m even). *)
Lemma uniform_kernel_profile (odd : bool) (s : R) :
  elliptic_kernel_profile odd 0 s =
  kernel_profile (elliptic_kernel_exponent R odd)
    (if odd then 6^-1 else - (3 / 4)) (if odd then 0 else 2^-1) s.
Proof.
case: odd; [exact: federer_5_2_11_kernel_odd|exact: federer_5_2_11_kernel_even].
Qed.

(** Source for [uniform_kernel_smooth]: Federer 5.2.9, p. 545, and
    5.2.11, p. 548, with the coefficients as parameters: (a, x) |->
    H^a_v(x) is of class infinity on the set of pairs with a elliptic
    and x <> 0. *)
Theorem uniform_kernel_smooth (odd : bool) (w : Y) :
  norm_class_all_orders hNZ hNY Dom (uniform_kernel odd w).
Proof.
have hVs := finite_norm_metric_separable hNY (@coordinate_basisP R k).
have hVc := finite_norm_metric_complete (hN := hNY) (@coordinate_basisP R k).
have h := parametric_sphere_kernel_smooth hVs hVc
  (elliptic_kernel_exponent_gt R odd) (fun s _ => uniform_kernel_profile odd s)
  (@coefficient_elliptic_interior R m k)
  (@coefficient_symbol_inverse_class R m k w).
exact: h.1.
Qed.

(** Source for [uniform_kernelE]: Federer 5.2.11, p. 548: the kernel
    H_v of the form Y is H^a_v with a the coefficients of Y. *)
Lemma uniform_kernelE (A : S_m H R^o 2) (odd : bool) (w : Y) (x : X) :
  elliptic_kernel A odd w x =
  uniform_kernel odd w (pr (coefficients_of_form A) x).
Proof.
rewrite /uniform_kernel /parametric_sphere_kernel block_pair_first
  block_pair_last /elliptic_kernel.
congr sphere_kernel; apply: funext=> u.
by rewrite /uniform_kernel_integrand block_pair_first block_pair_last
  coefficients_of_form_inv.
Qed.

Variables c M : R.
Hypothesis hc : 0 < c.

(** Source for [uniform_compact_set]: the set of pairs (a, x) with
    |a| <= P M, a with the rank-one bound c, and |x| = 1, used in place
    of the analysis of the constructions in Federer 5.2.13, p. 551. *)
Definition uniform_compact_set (z : Z) : Prop :=
  NA (pr1 z) <= P%:R * M /\ coefficient_rank_one_bound (pr1 z) c /\
  N (pr2 z) <= 1 /\ 1 <= N (pr2 z).

(** Source for [block_first_sub]: Federer 2.6.5, p. 120. *)
Lemma block_first_sub (z w : Z) : pr1 (z - w) = pr1 z - pr1 w.
Proof.
by rewrite -{1}(block_pair_split z) -{1}(block_pair_split w) block_pair_sub
  block_pair_first.
Qed.

(** Source for [block_last_sub]: Federer 2.6.5, p. 120. *)
Lemma block_last_sub (z w : Z) : pr2 (z - w) = pr2 z - pr2 w.
Proof.
by rewrite -{1}(block_pair_split z) -{1}(block_pair_split w) block_pair_sub
  block_pair_last.
Qed.

(** Source for [uniform_compact_set_closed]: the set is closed, as an
    intersection of sublevel and superlevel sets of continuous real
    functions on R^(P+m), Federer 2.2.7, p. 64. *)
Lemma uniform_compact_set_closed :
  closed [set z : real_norm_metric_space hNZ | uniform_compact_set z].
Proof.
pose g1 (z : Z) := NA (pr1 z).
pose g2 (z : Z) := N (pr2 z).
pose gq (uy : X * Y) (z : Z) :=
  dotY (coefficient_symbol (pr1 z) uy.1 uy.2) uy.2.
have hg1 : continuous (g1 : real_norm_metric_space hNZ -> real_line_metric R).
  apply: (@lipschitz_real_continuous R (P + m) g1 1 ler01)=> z w.
  rewrite mul1r /g1; apply: le_trans (inner_norm_reverse_triangle _ _ _) _.
  by rewrite -block_first_sub; exact: block_first_norm.
have hg2 : continuous (g2 : real_norm_metric_space hNZ -> real_line_metric R).
  apply: (@lipschitz_real_continuous R (P + m) g2 1 ler01)=> z w.
  rewrite mul1r /g2; apply: le_trans (inner_norm_reverse_triangle _ _ _) _.
  by rewrite -block_last_sub; exact: block_last_norm.
have hgq uy :
    continuous (gq uy : real_norm_metric_space hNZ -> real_line_metric R).
  have hL : 0 <= P%:R * N uy.1 ^+ 2 * NY uy.2 * NY uy.2.
    by rewrite !mulr_ge0 // ?exprn_ge0 // inner_norm_nonnegative.
  apply: (@lipschitz_real_continuous R (P + m) (gq uy) _ hL)=> z w.
  have hzw : pr1 z = pr1 w + pr1 (z - w).
    by rewrite block_first_sub addrC subrK.
  rewrite /gq hzw coefficient_symbol_add (bilDl (inner_bilinear hY)).
  rewrite addrC addKr.
  apply: le_trans (coefficient_symbol_pairing_bound _ _ _ _) _.
  have hn := inner_norm_nonnegative hX uy.1.
  have hny := inner_norm_nonnegative hY uy.2.
  have hb := block_first_norm (z - w).
  have -> : P%:R * NA (pr1 (z - w)) * N uy.1 ^+ 2 * NY uy.2 * NY uy.2 =
      P%:R * N uy.1 ^+ 2 * NY uy.2 * NY uy.2 * NA (pr1 (z - w)) by ring.
  exact: ler_wpM2l.
have hC1 := real_closed_lower_level_closed (t := P%:R * M) hg1.
have hC2 := real_closed_lower_level_closed (t := 1) hg2.
have hC3 := real_closed_upper_level_closed (t := 1) hg2.
have hCq : closed (\bigcap_(uy in [set: X * Y])
    [set z : real_norm_metric_space hNZ |
      c * N uy.1 ^+ 2 * NY uy.2 ^+ 2 <= gq uy z]).
  apply: closed_bigI=> uy _.
  exact: (real_closed_upper_level_closed (t := c * N uy.1 ^+ 2 * NY uy.2 ^+ 2)
    (hgq uy)).
have hAll := closedI hC1 (closedI hCq (closedI hC2 hC3)).
have -> : [set z : real_norm_metric_space hNZ | uniform_compact_set z] =
    [set z | g1 z <= P%:R * M] `&` ((\bigcap_(uy in [set: X * Y])
      [set z : real_norm_metric_space hNZ |
        c * N uy.1 ^+ 2 * NY uy.2 ^+ 2 <= gq uy z]) `&`
      ([set z | g2 z <= 1] `&` [set z | 1 <= g2 z])).
  apply/seteqP; split=> z /=.
    move=> [h1 [h2 [h3 h4]]]; split=> //; split=> //.
    by move=> [u y] _; exact: h2.
  move=> [h1 [h2 [h3 h4]]]; split=> //; split=> //.
  by move=> u y; exact: (h2 (u, y) Logic.I).
exact: hAll.
Qed.

(** Source for [uniform_compact_set_compact]: the set is compact,
    being closed and bounded in R^(P+m), Federer 2.5.10, p. 101. *)
Lemma uniform_compact_set_compact :
  compact [set z : real_norm_metric_space hNZ | uniform_compact_set z].
Proof.
have hB := @finite_norm_metric_ball_compact R Z NZ hNZ (P + m)
  (@coordinate_basis R (P + m)) (@coordinate_basisP R (P + m)) (P%:R * M + 1).
have hC := uniform_compact_set_closed.
apply: (subclosed_compact hC hB).
move=> z [h1 [_ [h2 _]]] /=.
rewrite -(block_pair_split z) block_pair_decomposition.
apply: le_trans (inner_norm_triangle _ _ _) _.
change (NZ (pr (pr1 z) 0) + NZ (pr 0 (pr2 z)) <= P%:R * M + 1).
rewrite block_pair_first_zero_norm block_pair_last_zero_norm.
exact: lerD.
Qed.

(** Source for [uniform_compact_set_domain]: the compact set lies in
    the open set of pairs (a, x) with a elliptic and x <> 0. *)
Lemma uniform_compact_set_domain : uniform_compact_set `<=` Dom.
Proof.
move=> z [_ [hb [_ h1]]]; split; first by exists c.
rewrite -(inner_norm_gt0 hX); exact: lt_le_trans ltr01 h1.
Qed.

(** Source for [uniform_kernel_bound]: Federer 5.2.13, p. 551, for
    the kernels H^a_v: for each sequence of directions there is K
    bounding the iterated directional derivatives of x |-> H^a_v(x)
    at every point of S^(m-1), uniformly for |a| <= P M with the
    rank-one bound c. *)
Lemma uniform_kernel_bound (odd : bool) (w : Y) (s : seq 'I_m) :
  exists K : R, 0 < K /\ forall (a : Ac) (x : X),
    NA a <= P%:R * M -> coefficient_rank_one_bound a c -> N x = 1 ->
    exists y : Y, has_norm_iterated_directional NY (fun x => Dom (pr a x))
      (fun x => uniform_kernel odd w (pr a x)) [seq e i | i <- s] x y /\
      NY y <= K.
Proof.
have [K [hK hb]] := iterated_directional_compact_bound
  (@block_domain_interior R P m _ (@coefficient_elliptic_interior R m k))
  (uniform_kernel_smooth odd w) s uniform_compact_set_compact
  uniform_compact_set_domain.
exists K; split=> // a x ha hr hx.
apply: hb; rewrite /uniform_compact_set block_pair_first block_pair_last hx.
by split.
Qed.

(** Source for [uniform_kernel_bound_H]: Federer 5.2.13, p. 551, for
    positive m: the bound of [uniform_kernel_bound] transferred to the
    kernels H_v of the forms Y (5.2.11(b), p. 548) through their
    coefficients. *)
Lemma uniform_kernel_bound_H (odd : bool) (w : Y) (s : seq 'I_m) :
  exists K : R, 0 < K /\
    forall (A : S_m H R^o 2) (x : X),
      is_strong_ellipticity_bound A c ->
      (symmetric_operator_norm (inner_norm_real_norm hH).1
        (fun r : R^o => (`|r|)%R) A <= M%:E)%E ->
      N x = 1 ->
      exists y : Y, has_norm_iterated_directional NY punctured
        (elliptic_kernel A odd w) [seq e i | i <- s] x y /\ NY y <= K.
Proof.
have [K [hK hb]] := uniform_kernel_bound odd w s.
exists K; split=> // A x hA hM hx.
have ha := coefficients_of_form_rank_one hA.
have [y [hy hyK]] := hb _ x (coefficients_of_form_norm hM) ha hx.
exists y; split; last exact: hyK.
have hdom : (fun x => Dom (pr (coefficients_of_form A) x)) = punctured.
  apply: funext=> x'; apply: propext.
  rewrite /block_domain block_pair_first block_pair_last.
  split=> [[_ hx']|hx'] //; split=> //.
  by exists c; split.
have hfun : (fun x => uniform_kernel odd w (pr (coefficients_of_form A) x)) =
    elliptic_kernel A odd w.
  by apply: funext=> x'; rewrite uniform_kernelE.
by rewrite -hdom -hfun.
Qed.
End UniformKernel.

Section Federer5213.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation e := (@coordinate_basis R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation punctured := (fun x : X => is_true (x != 0)).

(** Source for [federer_5_2_13_kernel_bound_H]: Federer 5.2.13,
    p. 551, the uniform bound on the kernels of 5.2.11: for 0 < c, M,
    the parity [odd] of m, v in R^k and a sequence of directions
    e_(i_1), ..., e_(i_r) of R^m, there is a finite K such that for
    every strongly elliptic form Y with ellipticity bound c and
    ||Y|| <= M and every x in S^(m-1) the iterated directional
    derivative D_(e_(i_1), ..., e_(i_r)) H_v(x) of the kernel H_v of
    5.2.11(b), p. 548, taken on R^m ~ {0} (3.1.11, p. 223), exists and
    has norm at most K. The constant depends only on m, k, c, M, v and
    the directions. *)
Theorem federer_5_2_13_kernel_bound_H (c M : R) (odd : bool) (w : Y)
    (s : seq 'I_m) :
  0 < c -> exists K : R, 0 < K /\
    forall (A : S_m H R^o 2) (x : X),
      is_strong_ellipticity_bound A c ->
      (symmetric_operator_norm (inner_norm_real_norm hH).1
        (fun r : R^o => (`|r|)%R) A <= M%:E)%E ->
      N x = 1 ->
      exists y : Y, has_norm_iterated_directional NY punctured
        (elliptic_kernel A odd w) [seq e i | i <- s] x y /\ NY y <= K.
Proof.
move=> hc; case: m s => [|n] s; last exact: uniform_kernel_bound_H.
exists 1; split=> // A x _ _ hx.
have hx0 : x = 0 by apply/ffunP=> [[]].
by move: hx; rewrite hx0 inner_norm0 => /eqP; rewrite eq_sym oner_eq0.
Qed.

(** Source for [federer_5_2_13_kernel_bound_H_family]: Federer 5.2.13,
    p. 551, for finitely many vectors v and sequences of directions at
    once: one finite K bounds all the iterated directional derivatives
    D_(e_(i_1), ..., e_(i_r)) H_v(x) of [federer_5_2_13_kernel_bound_H]
    for the pairs (v, (i_1, ..., i_r)) in the list [ws]. *)
Theorem federer_5_2_13_kernel_bound_H_family (c M : R) (odd : bool)
    (ws : seq (Y * seq 'I_m)) :
  0 < c -> exists K : R, 0 < K /\
    forall (A : S_m H R^o 2) (x : X),
      is_strong_ellipticity_bound A c ->
      (symmetric_operator_norm (inner_norm_real_norm hH).1
        (fun r : R^o => (`|r|)%R) A <= M%:E)%E ->
      N x = 1 -> forall p, p \in ws ->
      exists y : Y, has_norm_iterated_directional NY punctured
        (elliptic_kernel A odd p.1) [seq e i | i <- p.2] x y /\ NY y <= K.
Proof.
move=> hc; elim: ws=> [|p ws [K2 [hK2 hb2]]].
  by exists 1; split=> // A x _ _ _ p; rewrite in_nil.
have [K1 [hK1 hb1]] := federer_5_2_13_kernel_bound_H M odd p.1 p.2 hc.
exists (Num.max K1 K2); split; first by rewrite lt_max hK1.
move=> A x hA hM hx q; rewrite in_cons => /orP[/eqP->|hq].
  have [y [hy hyK]] := hb1 A x hA hM hx.
  by exists y; split; last by rewrite le_max hyK.
have [y [hy hyK]] := hb2 A x hA hM hx q hq.
by exists y; split; last by rewrite le_max hyK orbT.
Qed.
End Federer5213.
