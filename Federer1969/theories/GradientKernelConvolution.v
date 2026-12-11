(** Federer (1969), 5.2.11, p. 549, and 5.2.13, p. 551: the
    convolution
      Omega * DE = sum_i (e_i _| Omega) * D_i E
    for Omega : R^m -> Hom(R^m, R^k) with compact support and
    h_delta(Omega) < oo, and kernels D_i E : R^m ~ {0} -> Hom(R^k, R^k).
    The kernel D_i E is given through its columns
    K_(i,l) = D_i E(.)(v_l), and
      (e_i _| Omega) * D_i E = sum_l (Omega(.)(e_i))_l * K_(i,l).
    If every column is of class infinity, positively homogeneous of
    degree 1-m, and bounded together with its first and second partial
    derivatives by kappa on S^(m-1), then F = Omega * DE is of class 1,
      |DF(x) - DF(y)| <= (m k)^2 C beta |x - y|^delta,
    where C is the constant of 5.2.8(5) in [gradient_column_constant]
    and beta is a Hölder constant of Omega, and
    |F(x)| <= C' |x|^(1-m) for large |x| (5.2.11, p. 549). The factor
    (m k)^2 comes from the passage between the square norm of 1.7.9 on
    Hom(R^m, R^k) and the entries of linear maps. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import EuclideanBallVolume Hom TensorUP Bilinear
  GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerNorm InnerMetric HilbertFormCompactness FiniteCoordinates
  FiniteNormMetricPolish RealNormUP NormMetric CompleteMetricUP
  NormDifferentialUP NormClassOneUP NormRegularity NormRegularityOperations
  NormDifferentialArithmetic NormDifferentialLinear NormOpenDomainLaws
  NormPartialDerivative RealPower RealPowerContinuity
  EuclideanLebesgueDimensions PartialFunctionUP PartialFunctionBasic MeasureUP
  MeasureVectorIntegralUP MeasureVectorIntegralZero
  TotalVectorIntegralArithmetic EssentialHomogeneityUP
  EssentialKernelConvolutionUP CurrentMapDifferential EuclideanCoordinateHom
  EuclideanCoordinateMetric ClassOneWeakHarmonic Federer5214Lemmas
  InnerNormInequalities GradientKernelColumn.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section GradientKernelConvolution.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation Z := (Hom Y Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation punctured := (fun w : X => is_true (w != 0)).
Local Notation e := (@coordinate_basis R m).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation D := (@current_map_differential R m k).
Local Notation scale := (fun (a : R^o) (y : Y) => a *: y).
Local Notation apply_operator := (fun (y : Y) (z : Z) => z y).
Local Notation YT := (real_norm_metric_space GY).

(** Source for [gradient_kernel_hom]: the element of Hom(R^k, R^k)
    with the columns g_1, ..., g_k, as D_i E(x) in Federer 5.2.11,
    p. 549: y |-> sum_l y_l g_l. *)
Definition gradient_kernel_hom (g : 'I_k -> Y) : Z := @coordinate_hom R k Y g.

(** Source for [is_gradient_kernel_convolution]: Federer 5.2.11,
    p. 549: F = Omega * DE = sum_i (e_i _| Omega) * D_i E, each term
    being the convolution of 5.2.7, p. 542, with the pairing
    <y, z> = z(y) of y in R^k and z in Hom(R^k, R^k). *)
Definition is_gradient_kernel_convolution (Kf : 'I_m -> X -> Z)
    (Om : X -> H) (F : X -> Y) :=
  exists g : 'I_m -> X -> Y,
    (forall i, is_bilinear_kernel_convolution GY apply_operator
      (fun x => Om x (e i)) (Kf i) (g i)) /\
    forall x, F x = \sum_i g i x.

(** Source for [hom_entry_le_norm]: Federer 1.7.9, p. 35: each entry
    <e_i, L(e_j)> of L in Hom(R^m, R^k) is bounded by the norm of L. *)
Lemma hom_entry_le_norm (L : H) (i : 'I_m) (l : 'I_k) :
  `|L (e i) l| <= NH L.
Proof.
rewrite -(ler_pXn2r (n := 2)) ?nnegrE ?inner_norm_nonnegative //.
rewrite elliptic_hom_norm_square real_normK; last exact: num_real.
rewrite (bigD1 i) //= (bigD1 l) //= -addrA lerDl.
apply: addr_ge0; first by apply: sumr_ge0=> j _; exact: sqr_ge0.
by apply: sumr_ge0=> i' _; apply: sumr_ge0=> j _; exact: sqr_ge0.
Qed.

Let sum_sqr_le (I : Type) (s : seq I) (a : I -> R) :
  (forall i, 0 <= a i) -> \sum_(i <- s) a i ^+ 2 <= (\sum_(i <- s) a i) ^+ 2.
Proof.
move=> ha; elim: s=> [|i s ih]; first by rewrite !big_nil expr0n.
rewrite !big_cons sqrrD -addrA lerD2l.
have hs : 0 <= \sum_(j <- s) a j by apply: sumr_ge0=> j _.
apply: le_trans ih _; rewrite lerDr.
by rewrite mulrn_wge0 // mulr_ge0.
Qed.

(** Source for [hom_norm_le_entries]: Federer 1.7.9, p. 35: the norm of
    L in Hom(R^m, R^k) is at most the sum of the absolute values of its
    entries. *)
Lemma hom_norm_le_entries (L : H) :
  NH L <= \sum_(i < m) \sum_(l < k) `|L (e i) l|.
Proof.
have h0 : 0 <= \sum_(i < m) \sum_(l < k) `|L (e i) l|.
  by apply: sumr_ge0=> i _; apply: sumr_ge0=> l _.
rewrite -(ler_pXn2r (n := 2)) ?nnegrE ?inner_norm_nonnegative //.
rewrite elliptic_hom_norm_square.
apply: le_trans (sum_sqr_le _ _) => [|i]; last first.
  by apply: sumr_ge0=> l _.
apply: ler_sum=> i _.
apply: le_trans (sum_sqr_le _ _) => [|l]; last exact: normr_ge0.
by apply: ler_sum=> l _; rewrite real_normK // num_real.
Qed.

(** Source for [coordinate_le_norm]: Federer 1.7.1, p. 28:
    |y_l| <= |y| for y in R^k. *)
Lemma coordinate_le_norm (y : Y) (l : 'I_k) : `|y l| <= NY y.
Proof.
have h := euclidean_coordinate_bound y l.
by rewrite euclidean_coordinate_unit_norm mulr1 in h.
Qed.

Let hInt (x : X) : norm_domain_interior N setT x :=
  norm_full_domain_interior N x.

Let sum_pair_const (a : R) : \sum_(p : 'I_m * 'I_k) a = (m * k)%:R * a.
Proof. by rewrite sumr_const card_prod !card_ord mulr_natl. Qed.

Let sum_ord_const (a : R) :
  \sum_(j < m) \sum_(l < k) a = (m * k)%:R * a.
Proof.
by rewrite !sumr_const !card_ord -mulrnA (mulnC k m) mulr_natl.
Qed.

Let class_sum (I : Type) (s : seq I) (G : I -> X -> Y) :
  (forall p, norm_class GX GY setT (G p) 1%N) ->
  norm_class GX GY setT (fun x => \sum_(p <- s) G p x) 1%N.
Proof.
move=> hG; elim: s=> [|p s ih].
  have -> : (fun x : X => \sum_(p <- [::]) G p x) = (fun _ => 0).
    by apply: funext=> x; rewrite big_nil.
  by apply: norm_class_constant=> x _; exact: hInt.
have -> : (fun x => \sum_(q <- p :: s) G q x) =
    (fun x => G p x + \sum_(q <- s) G q x).
  by apply: funext=> x; rewrite big_cons.
exact: norm_class_add (hG p) ih.
Qed.

Let differential_sum (I : Type) (s : seq I) (G : I -> X -> Y)
    (L : I -> Hom X Y) (x : X) :
  (forall p, has_norm_differential N NY setT (G p) x (L p)) ->
  has_norm_differential N NY setT (fun z => \sum_(p <- s) G p z) x
    (\sum_(p <- s) L p).
Proof.
move=> hG; elim: s=> [|p s ih].
  have -> : (fun z : X => \sum_(p <- [::]) G p z) = (fun _ => 0).
    by apply: funext=> z; rewrite big_nil.
  by rewrite big_nil; exact: (norm_differential_constant GX GY 0 (hInt x)).
have -> : (fun z => \sum_(q <- p :: s) G q z) =
    (fun z => G p z + \sum_(q <- s) G q z).
  by apply: funext=> z; rewrite big_cons.
rewrite big_cons; exact: (norm_differential_add GY (hG p) ih).
Qed.

Let integral_sum (I : Type) (s : seq I) (G : I -> X -> Y) (y : I -> Y) :
  (forall p, is_measure_vector_integral mu
    (partial_function_total (fun w => (G p w : YT))) (y p)) ->
  is_measure_vector_integral mu
    (partial_function_total (fun w => (\sum_(p <- s) G p w : YT)))
    (\sum_(p <- s) y p).
Proof.
move=> hG; elim: s=> [|p s ih].
  have -> : (fun w : X => (\sum_(p <- [::]) G p w : YT)) =
      (fun _ => (0 : YT)).
    by apply: funext=> w; rewrite big_nil.
  rewrite big_nil.
  exact: (@measure_vector_integral_zero R X Y NY GY mu
    (euclidean_lebesgue_is_measure R m)).
have -> : (fun w => (\sum_(q <- p :: s) G q w : YT)) =
    (fun w => (G p w + \sum_(q <- s) G q w : YT)).
  by apply: funext=> w; rewrite big_cons.
rewrite big_cons.
exact: (@total_vector_integral_add R X Y NY GY mu
  (euclidean_lebesgue_is_measure R m) (G p) _ _ _ (hG p) ih).
Qed.

Let hom_sum_apply (I : Type) (s : seq I) (G : I -> H) (v : X) :
  (\sum_(i <- s) G i) v = \sum_(i <- s) G i v.
Proof.
elim: s => [|a s IH]; first by rewrite !big_nil hom_zeroE.
by rewrite !big_cons hom_addE IH.
Qed.

Let norm_sum_le (I : Type) (s : seq I) (v : I -> Y) :
  NY (\sum_(p <- s) v p) <= \sum_(p <- s) NY (v p).
Proof.
elim: s=> [|p s ih]; first by rewrite !big_nil inner_norm0.
rewrite !big_cons; apply: le_trans (inner_norm_triangle hY _ _) _.
exact: lerD.
Qed.

Section Estimates.
Variables (Kc : 'I_m -> 'I_k -> X -> Y)
  (Kci : 'I_m -> 'I_k -> 'I_m -> X -> Y)
  (Kcii : 'I_m -> 'I_k -> 'I_m -> 'I_m -> X -> Y) (kappa : R).
Hypotheses (hm0 : (0 < m)%N) (hkappa : 0 < kappa).
Hypothesis hK : forall i l, norm_class_all_orders GX GY punctured (Kc i l).
Hypothesis hHom : forall i l,
  kernel_positively_homogeneous (1 - m%:R) (Kc i l).
Hypothesis hKi : forall i l (j : 'I_m) w, w != 0 ->
  has_norm_partial_derivative NY (Kc i l) w j (Kci i l j w).
Hypothesis hKii : forall i l (j j' : 'I_m) w, w != 0 ->
  has_norm_partial_derivative NY (Kci i l j) w j' (Kcii i l j j' w).
Hypothesis hB0 : forall i l u, N u = 1 -> NY (Kc i l u) <= kappa.
Hypothesis hB1 : forall i l j u, N u = 1 -> NY (Kci i l j u) <= kappa.
Hypothesis hB2 : forall i l j j' u, N u = 1 -> NY (Kcii i l j j' u) <= kappa.

(** Source for [gradient_kernel_convolution_estimates]: Federer 5.2.11,
    p. 549, and 5.2.13, p. 551, with 5.2.8(5), p. 543: for Omega with
    |Omega(x) - Omega(y)| <= beta |x - y|^delta, 0 < delta < 1, and
    Omega = 0 outside B(0,r), the convolution F = Omega * DE with the
    kernels D_i E = [gradient_kernel_hom] (K_(i,1), ..., K_(i,k)) exists,
    is of class 1, satisfies
      |DF(x) - DF(y)| <= (m k)^2 C beta |x - y|^delta
    with C = [gradient_column_constant], and |F(x)| <= C' |x|^(1-m)
    for |x| >= 2(r+1). *)
Theorem gradient_kernel_convolution_estimates (Om : X -> H)
    (beta r delta : R) :
  0 < delta < 1 -> 0 <= beta -> 0 <= r ->
  (forall x y, NH (Om x - Om y) <= beta * real_power (N (x - y)) delta) ->
  (forall x, r < N x -> Om x = 0) ->
  exists F : X -> Y,
    is_gradient_kernel_convolution
      (fun i w => gradient_kernel_hom (fun l => Kc i l w)) Om F /\
    norm_class GX GY setT F 1%N /\
    (forall x y, NH (D setT F x - D setT F y) <=
      ((m * k) ^ 2)%:R * gradient_column_constant m kappa delta * beta *
        real_power (N (x - y)) delta) /\
    exists C : R, forall x, 2 * (r + 1) <= N x ->
      NY (F x) <= C * real_power (N x) (1 - m%:R).
Proof.
move=> hDelta hBeta hr hHolder hOff.
have [hd0 hd1] := andP hDelta.
pose i0 := Ordinal hm0.
pose z0 := (r + 1) *: e i0.
have hz0 : N z0 = r + 1.
  rewrite /z0 inner_normZ euclidean_coordinate_unit_norm mulr1 ger0_norm //.
  by move: hr; lra.
pose Mf := beta * real_power (2 * r + 1) delta.
have hMf0 : 0 <= Mf := mulr_ge0 hBeta (real_power_nonnegative _ _).
have hOmB x : NH (Om x) <= Mf.
  case: (lerP (N x) r)=> hx; last first.
    by rewrite hOff // inner_norm0.
  have hO0 : Om z0 = 0 by apply: hOff; rewrite hz0 ltrDl ltr01.
  have h := hHolder x z0; rewrite hO0 subr0 in h.
  apply: le_trans h _; apply: ler_wpM2l=> //.
  apply: real_power_monotone; first exact: inner_norm_nonnegative.
    have hT := inner_norm_triangle hX x (- z0).
    rewrite inner_normN hz0 in hT.
    by apply: le_trans hT _; move: hx; lra.
  exact: hd0.
pose f (p : 'I_m * 'I_k) (x : X) : R^o := Om x (e p.1) p.2.
have hfB p z : `|f p z| <= Mf := le_trans (hom_entry_le_norm _ _ _) (hOmB z).
have hfOff p z : r < N z -> f p z = 0.
  by move=> hz; rewrite /f hOff // hom_zeroE ffunE.
have hfH p z z' : `|f p z - f p z'| <= beta * real_power (N (z - z')) delta.
  have -> : f p z - f p z' = (Om z - Om z') (e p.1) p.2.
    have -> : Om z - Om z' = Om z + (-1) *: Om z' by rewrite scaleN1r.
    by rewrite hom_addE hom_scaleE !ffunE scaleN1r.
  exact: le_trans (hom_entry_le_norm _ _ _) (hHolder z z').
have hCol p := gradient_kernel_column hm0 hkappa (hK p.1 p.2)
  (hHom p.1 p.2) (hKi p.1 p.2) (hKii p.1 p.2) (hB0 p.1 p.2) (hB1 p.1 p.2)
  (hB2 p.1 p.2) hDelta hBeta hr hMf0 (hfB p) (hfOff p) (hfH p).
have [q hq] := choice hCol.
pose F x := \sum_(p : 'I_m * 'I_k) q p x.
have hq1 p : norm_class GX GY setT (q p) 1%N := (hq p).2.1.
exists F; split.
  exists (fun i x => \sum_(l < k) q (i, l) x); split.
    move=> i x.
    have hI := @integral_sum _ (index_enum 'I_k)
      (fun l w => scale (f (i, l) (x - w)) (Kc i l w)) (fun l => q (i, l) x)
      (fun l => (hq (i, l)).1 x).
    suff -> : (fun w => (apply_operator (Om (x - w) (e i))
        (gradient_kernel_hom (fun l => Kc i l w)) : YT)) =
      (fun w => (\sum_(l <- index_enum 'I_k)
        scale (f (i, l) (x - w)) (Kc i l w) : YT)) by exact: hI.
    by apply: funext=> w.
  move=> x; rewrite /F pair_big; apply: eq_bigr=> [[i l]] _.
  by [].
split; first exact: (@class_sum _ (index_enum _) q hq1).
split.
  move=> x y.
  pose P p (j : 'I_m) z := D setT (q p) z (e j).
  have hPp p j z : has_norm_partial_derivative NY (q p) z j (P p j z).
    exact: (norm_differential_partial GX GY
      (elliptic_class_one_current_differential (hq1 p) Logic.I) j).
  have hDF z : D setT F z = \sum_(p : 'I_m * 'I_k) D setT (q p) z.
    apply: current_map_differential_unique.
    apply: (@differential_sum _ (index_enum _) q) => p.
    exact: elliptic_class_one_current_differential (hq1 p) Logic.I.
  pose cc := gradient_column_constant m kappa delta * beta *
    real_power (N (x - y)) delta.
  have hcol p j : NY (P p j x - P p j y) <= cc.
    have h := (hq p).2.2.1 j (P p j) (hPp p j) y (x - y).
    by rewrite [y + _]addrC subrK in h.
  have hEval z (v : X) : D setT F z v = \sum_(p : 'I_m * 'I_k) D setT (q p) z v.
    by rewrite hDF hom_sum_apply.
  apply: le_trans (hom_norm_le_entries _) _.
  apply: (@le_trans _ _ (\sum_(j < m) \sum_(l < k) ((m * k)%:R * cc))).
    apply: ler_sum=> j _; apply: ler_sum=> l _.
    apply: le_trans (coordinate_le_norm _ l) _.
    have -> : (D setT F x - D setT F y) (e j) =
        \sum_(p : 'I_m * 'I_k) (P p j x - P p j y).
      have -> : D setT F x - D setT F y = D setT F x + (-1) *: D setT F y.
        by rewrite scaleN1r.
      rewrite hom_addE hom_scaleE (hEval x) (hEval y) scaleN1r -sumrN.
      by rewrite -big_split; apply: eq_bigr=> p _.
    apply: le_trans (norm_sum_le _ _) _.
    apply: le_trans (ler_sum _ (fun p _ => hcol p j)) _.
    by rewrite sum_pair_const.
  rewrite sum_ord_const /cc !mulrA -natrM.
  by rewrite expnS expn1.
pose b := Mf * kappa * real_power 2^-1 (1 - m%:R) *
  (euclidean_unit_ball_volume R m * (r + 1) ^+ m).
exists ((m * k)%:R * b)=> x hx.
apply: le_trans (norm_sum_le _ _) _.
have -> : (m * k)%:R * b * real_power (N x) (1 - m%:R) =
    \sum_(p : 'I_m * 'I_k) (b * real_power (N x) (1 - m%:R)).
  by rewrite sum_pair_const mulrA.
apply: ler_sum=> p _; apply: le_trans ((hq p).2.2.2 x hx) _.
rewrite real_power_product; last 2 first.
- exact: inner_norm_nonnegative.
- by rewrite invr_ge0.
rewrite /b le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

End Estimates.
End GradientKernelConvolution.
