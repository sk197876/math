(** Federer (1969), 5.2.8, p. 544, closing remark: preparation for
    kernels which are essentially homogeneous of degree 1-m. Such a
    kernel K equals log|x| P(x) + Q(x), where P = 0 unless m = 1, in
    which case P is constant. Each partial derivative D_i K is
    positively homogeneous of degree -m, and its integral over the unit
    sphere S^(m-1) vanishes, as in the first conclusion of 5.2.8(5).
    In case m = 1 the sphere is {1, -1} and the vanishing follows from
    the antisymmetry D_1 K(-1) = -D_1 K(1). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness FiniteCoordinates RealNormUP
  NormMetric NormDifferentialUP NormClassOneUP NormRegularity
  NormedCurveDerivativeUP NormPartialDerivative RealPower RealExponentialSealed
  RealExponentialLaws HomogeneousPolynomialFunctions EssentialHomogeneityUP
  EssentialKernelDirectionalDerivative EuclideanOneCoordinate
  EuclideanOneNormDifferential RadialSphereIntegral RadialLineSphere
  HausdorffMeasure MeasureSubsetIntegral SummableRealFunctionUP
  ContinuousRealFunctional KernelDerivativeMeanZeroFunctional.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EssentialKernelNegativeDegree.
Variable R : realType.
Variables X V : lmodType R.
Variable N : X -> R.
Hypothesis hN : is_real_norm N.

(** Source for [essential_kernel_negative_degree_homogeneous]: Federer
    5.2.7, p. 541. If the degree is negative, then it is not a
    nonnegative integer. Hence the logarithmic part P vanishes, and the
    kernel is positively homogeneous off the origin. *)
Lemma essential_kernel_negative_degree_homogeneous (degree : R) (K : X -> V) :
  degree < 0 -> is_essentially_homogeneous_kernel N degree K ->
  kernel_positively_homogeneous degree K.
Proof.
move=> hd [P [Q [hP [hQ hK]]]].
have hP0 x : P x = 0.
  case: hP=> [hP|[d [hdd _]]]; first exact: hP.
  by exfalso; move: hd; rewrite hdd ltNge ler0n.
move=> x t hx ht.
have htx := kernel_positive_dilation_nonzero hN hx ht.
by rewrite (hK _ htx) (hK _ hx) !hP0 !scaler0 !add0r (hQ x t hx ht).
Qed.
End EssentialKernelNegativeDegree.

Section EssentialKernelUnitDegree.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation punctured := (fun w : X => is_true (w != 0)).
Local Notation E i := (@coordinate_basis R m i).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.

(** Source for [essential_kernel_unit_degree_partial]: Federer 5.2.7,
    p. 542, and 5.2.8(5), p. 543. If K is of class infinity on
    R^m \ {0} and essentially homogeneous of degree 1-m, then its
    partial derivative D_i K is of class infinity there, essentially
    homogeneous of degree -m by 5.2.7, and hence positively homogeneous
    of degree -m. *)
Lemma essential_kernel_unit_degree_partial (K : X -> V) (D : X -> Hom X V)
    (i : 'I_m) :
  (0 < m)%N -> norm_class_all_orders hN hNV punctured K ->
  is_essentially_homogeneous_kernel N (1 - m%:R) K ->
  (forall x, punctured x -> has_norm_differential N NV punctured K x (D x)) ->
  [/\ norm_class_all_orders hN hNV punctured (fun x => D x (E i)),
    kernel_positively_homogeneous (- m%:R) (fun x => D x (E i)) &
    forall w, w != 0 -> has_norm_partial_derivative NV K w i (D w (E i))].
Proof.
move=> hm hK hHom hD.
have [hClass hHom1] :=
  @essential_kernel_first_directional_derivative R m V NV hNV K D
    (1 - m%:R) (E i) hK hHom hD.
have hDeg : 1 - m%:R - 1 = - m%:R :> R by ring.
rewrite hDeg in hHom1.
have hNeg : - m%:R < 0 :> R by rewrite oppr_lt0 ltr0n.
split=> //.
- exact: (essential_kernel_negative_degree_homogeneous hN hNeg hHom1).
- by move=> w hw; exact: (norm_differential_partial hN hNV (hD w hw) i).
Qed.
End EssentialKernelUnitDegree.

Section EssentialKernelLine.
Variable R : realType.
Local Notation X := (R_n R 1).
Local Notation E := (@euclidean_one_embed R).
Local Notation e0 := (@coordinate_basis R 1 ord0).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.

(** Source for [essential_line_shift]: Federer 5.2.8, p. 544. On the
    line R^1 the coordinate translation of the point t by h is the
    point t + h. *)
Lemma essential_line_shift (t h : R) : E t + h *: e0 = E (t + h).
Proof.
by apply/ffunP=> j; rewrite (ord1 j) !ffunE eqxx; congr (_ + _); exact: mulr1.
Qed.

(** Source for [essential_line_scale]: Federer 5.2.8, p. 544. On the
    line R^1 the dilation of the point t by c is the point c t. *)
Lemma essential_line_scale (c t : R) : c *: E t = E (c * t).
Proof.
by apply/ffunP=> j; rewrite (ord1 j) !ffunE.
Qed.

(** Source for [essential_line_nonzero]: Federer 5.2.8, p. 544. A
    nonzero real number gives a nonzero point of R^1. *)
Lemma essential_line_nonzero (t : R) : t != 0 -> E t != 0.
Proof.
move=> ht; apply/eqP=> h0; move/eqP: ht; apply.
by rewrite -(@euclidean_one_embedK R t) /euclidean_one_project h0 ffunE.
Qed.

(** Source for [essential_line_kernel_partial_antisymmetric]: Federer
    5.2.8, pp. 543–544, the first conclusion of 5.2.8(5) for an
    essentially homogeneous kernel on R^1 of degree 0. If
    K(t x) = K(x) + log(t) P(x) for t > 0 and x <> 0, and P(-1) = P(1),
    then K(-1 + h) - K(-1) = K(1 - h) - K(1) for |h| < 1. Hence
    D_1 K(-1) = -D_1 K(1). *)
Lemma essential_line_kernel_partial_antisymmetric (K P : X -> V) (v w : V) :
  P (E (-1)) = P (E 1) ->
  (forall t x, 0 < t -> x != 0 ->
    K (t *: x) = K x + RealExponential.logarithm t *: P x) ->
  has_norm_partial_derivative NV K (E 1) ord0 v ->
  has_norm_partial_derivative NV K (E (-1)) ord0 w -> w = - v.
Proof.
move=> hP hK hv hw.
have h1 : E 1 != 0 := essential_line_nonzero (oner_neq0 R).
have hm1 : E (-1) != 0.
  by apply: essential_line_nonzero; rewrite oppr_eq0 oner_neq0.
have hDiff (h : R) : `|h| < 1 ->
    K (E (-1) + h *: e0) - K (E (-1)) = K (E 1 + (- h) *: e0) - K (E 1).
  move=> hh.
  have hpos : 0 < 1 - h.
    by move: hh; rewrite ltr_norml=> /andP [_ hh]; rewrite subr_gt0.
  have hL : E (-1) + h *: e0 = (1 - h) *: E (-1).
    by rewrite essential_line_shift essential_line_scale; congr E; ring.
  have hR : E 1 + (- h) *: e0 = (1 - h) *: E 1.
    by rewrite essential_line_shift essential_line_scale; congr E; ring.
  rewrite hL hR (hK _ _ hpos hm1) (hK _ _ hpos h1) hP.
  by rewrite [LHS]addrC [RHS]addrC !addKr.
have hLim : has_norm_partial_derivative NV K (E (-1)) ord0 (- v).
  move=> e he.
  have [d [hd hd']] := hv e he.
  exists (Num.min d 1); split; first by rewrite lt_min hd ltr01.
  move=> h /andP [h0 hhd].
  have hh1 : `|h| < 1 by move: hhd; rewrite lt_min=> /andP [].
  have hhd' : `|h| < d by move: hhd; rewrite lt_min=> /andP [].
  have hNeg : 0 < `|- h| < d by rewrite normrN h0 hhd'.
  have hIneq := hd' (- h) hNeg.
  rewrite /= (hDiff h hh1).
  have hEq : h^-1 *: (K (E 1 + (- h) *: e0) - K (E 1)) - - v =
      - ((- h)^-1 *: (K (E 1 + (- h) *: e0) - K (E 1)) - v).
    set D := K (E 1 + _) - K (E 1).
    by rewrite invrN scaleNr opprD !opprK.
  by rewrite hEq (real_seminorm_negate hNV.1).
exact: (norm_partial_derivative_unique hNV hw hLim).
Qed.
End EssentialKernelLine.

Section EssentialKernelHolderClassMeanZero.
Variable R : realType.
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.

(** Source for [essential_kernel_derivative_functional_mean_zero]:
    Federer 5.2.8(5), p. 543, first conclusion, for a kernel which is
    essentially homogeneous of degree 1-m, as needed in the closing
    remark on p. 544. If m > 1, then the degree is negative and the
    kernel is positively homogeneous, so that the proof of 5.2.8(5)
    applies. If m = 1, then the integral over S^0 = {1, -1} with respect
    to H^0 is the sum of the two values, and D_1 K(-1) = -D_1 K(1). *)
Theorem essential_kernel_derivative_functional_mean_zero m (i : 'I_m)
    (K Ki : R_n R m -> V) (a : {linear V -> R^o}) :
  (0 < m)%N ->
  norm_class_all_orders (inner_norm_real_norm (@euclidean_inner_productP R m))
    hNV (fun w : R_n R m => is_true (w != 0)) K ->
  is_essentially_homogeneous_kernel
    (inner_norm (@euclidean_inner_productP R m)) (1 - m%:R) K ->
  (forall w, w != 0 -> has_norm_partial_derivative NV K w i (Ki w)) ->
  is_continuous_real_functional hNV a ->
  is_measure_subset_integral
    (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R m)) (m-1))
    [set u : R_n R m | inner_norm (@euclidean_inner_productP R m) u = 1]
    (real_total_integrand (fun u => a (Ki u))) 0%:E.
Proof.
case: m i K Ki=> [|[|k]] i K Ki //.
- move=> _ hK hHom hKi ha.
  have hi : i = ord0 := ord1 i.
  subst i.
  have [P [Q [hP [hQ hRep]]]] := hHom.
  have hN1 := inner_norm_real_norm (@euclidean_inner_productP R 1).
  have hDil := essentially_homogeneous_kernel_dilation hN1 hP hQ hRep.
  have hDil0 t x : 0 < t -> x != 0 ->
      K (t *: x) = K x + RealExponential.logarithm t *: P x.
    move=> ht hx; rewrite (hDil t x ht hx).
    by rewrite subrr real_power_zero_exponent scale1r.
  have hPsym : P (euclidean_one_embed (-1)) = P (euclidean_one_embed 1).
    have hM : euclidean_one_embed (-1) = (-1) *: euclidean_one_embed (R:=R) 1.
      by rewrite essential_line_scale mulr1.
    case: hP=> [hP|[d [hd [phi hphi]]]]; first by rewrite !hP.
    have hd0 : d = 0%N.
      by move/eqP: hd; rewrite subrr eq_sym pnatr_eq0=> /eqP.
    subst d.
    by rewrite hM !hphi sform_polynomial_scale_argument expr0 scale1r.
  have h1 : euclidean_one_embed (R:=R) 1 != 0 :=
    essential_line_nonzero (oner_neq0 R).
  have hm1 : euclidean_one_embed (R:=R) (-1) != 0.
    by apply: essential_line_nonzero; rewrite oppr_eq0 oner_neq0.
  have hAnti := essential_line_kernel_partial_antisymmetric hNV hPsym hDil0
    (hKi _ h1) (hKi _ hm1).
  have hS := @radial_line_sphere_integral R (fun u => a (Ki u)) 1 ltr01.
  have hS' := (radial_sphere_integral_graph _ _ _).1 hS.
  by rewrite hAnti linearN addrN in hS'.
- move=> hm hK hHom hKi ha.
  have hNeg : 1 - k.+2%:R < 0 :> R.
    by rewrite subr_lt0 ltr1n.
  have hHom' := essential_kernel_negative_degree_homogeneous
    (inner_norm_real_norm (@euclidean_inner_productP R k.+2)) hNeg hHom.
  exact: (kernel_derivative_functional_mean_zero hm hK hKi hHom' ha).
Qed.
End EssentialKernelHolderClassMeanZero.
