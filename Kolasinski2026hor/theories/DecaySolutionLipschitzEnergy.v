(** MK2, proof of Lemma 9.12. The Lipschitz bound and the
    value at the centre control the two quadratic norms of g
    on the comparison ball. The differential is bounded in
    the Hilbert norm by summing over the base coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal ereal normedtype lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm InnerNormedTopology InnerNormTopologyAdapters InnerNormInequalities HilbertFormCompactness
  RealNormUP NormDifferentialUP NormDifferentialLipschitzBound FiniteCoordinates
  EuclideanHomInnerCharts HomInnerCoordinates OrthonormalFamilies EuclideanLinearMaps
  EuclideanStiefelInnerSplitting SphereIntegralParametric
  EuclideanLebesgueDimensions EuclideanBallVolume CoveringFamilyUP MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralComparison FiniteMeasureBoundedNorm SummableRealFunctionUP
  TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP.
From MK2 Require Import VectorSobolevTrace DecaySolutionPoincare.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySolutionLipschitzEnergy.
Variables (R : realType) (k l : nat) (r Lambda : R).
Local Notation E n := (R_n R n).
Local Notation IP n := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space (IP k)).
Local Notation N n := (inner_norm (IP n)).
Local Notation hN n := (inner_norm_real_norm (IP n)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R k l)).
Local Notation H := (Hom (E k) (E l)).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation U := (@metric_open_ball R X (0:X) r).
Local Notation mu := (measure_restrict Leb U).
Local Notation is_mu := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R k) U).
Local Notation mass := (fine (Leb U)).
Local Notation L := (total_scalar_lp mu (2:R)%:E).
Local Notation norm := (finite_total_scalar_lp_norm mu (2:R)%:E).
Local Notation e := (@coordinate_basis R k).
Hypothesis hU : forall x, U x -> norm_domain_interior (N k) U x.

Local Lemma quadratic_norm_uniform_bound (f : X -> R) (b : R) :
  mu setT=mass%:E -> 0 <= mass -> 0 <= b -> L f ->
  measure_almost_everywhere mu [set x : X | `|f x| <= b] ->
  norm f <= b*Num.sqrt mass.
Proof.
move=> mass_eq mass0 b0 lp_f bound.
have norm0 : 0 <= norm f := function_seminorm_nonnegative
  (@finite_total_scalar_lp_norm_laws R X mu is_mu (2:R)%:E) lp_f.
have mon : (((norm f)^+2)%:E <= ((b^+2)*mass)%:E)%E.
  apply: (@measure_integral_monotone R X mu is_mu _ _ _ _
    (@mk2_9_12_lp_squared_integral R k r f lp_f)
    (@finite_measure_constant_integral R X mu is_mu mass (b^+2) mass_eq)).
  apply: (@measure_almost_everywhere_mono R X mu is_mu _ _ _ bound)=> x bx.
  exists ((f x)^+2)%:E, (b^+2)%:E; split; first by rewrite real_total_integrand_graph.
  split; first by [].
  have sq_abs : `|f x|^+2 = (f x)^+2 by rewrite -normrX ger0_norm ?sqr_ge0.
  rewrite lee_fin -sq_abs (ler_sqr (normr_ge0 (f x)) b0).
  exact: bx.
have rhs0 : 0 <= b*Num.sqrt mass := mulr_ge0 b0 (sqrtr_ge0 mass).
by rewrite -(ler_sqr norm0 rhs0) exprMn sqr_sqrtr //; move: mon; rewrite lee_fin.
Qed.

Theorem mk2_9_12_lipschitz_comparison_energy (g : E k -> E l) (D : E k -> H) :
  0 < r -> 0 <= Lambda -> g 0 = 0 ->
  (forall x y, N l (g x-g y) <= Lambda*N k (x-y)) ->
  @mk2_6_2_vector_w1p R k l U hU 2 g D ->
  measure_almost_everywhere mu [set x : X | has_norm_differential (N k) (N l) setT g x (D x)] ->
  norm (fun x => N l (g x)) <= Lambda*r*Num.sqrt mass /\
  norm (fun x => NH (D x)) <= Num.sqrt (k%:R:R)*Lambda*Num.sqrt mass.
Proof.
move=> r0 Lambda0 centred lipschitz [_ [_ [lp_g [lp_D _]]]] differential.
have volume : Leb U = (euclidean_unit_ball_volume R k*r^+k)%:E.
  have ball : U = [set z : X | `|z-(0:X)| < r].
    by apply/seteqP; split=> z; rewrite /metric_open_ball /= metric_sym
      inner_metric_distanceE inner_norm_topologyE.
  by rewrite ball (@euclidean_ball_measure R k (0:X) r r0).
have mass_eq : mu setT = mass%:E by rewrite /measure_restrict setIT volume.
have mass0 : 0 <= mass.
  exact: (fine_ge0 (measure_nonnegative (@euclidean_lebesgue_is_measure R k) U)).
split.
- apply: (@quadratic_norm_uniform_bound _ (Lambda*r) mass_eq mass0 (mulr_ge0 Lambda0 (ltW r0)) lp_g).
  apply: (@measure_almost_everywhere_mono R X mu is_mu U _ _
    (@measure_restrict_almost_everywhere_set R X Leb (@euclidean_lebesgue_is_measure R k) U)).
  move=> x Ux.
  change (is_true (`|N l (g x)| <= Lambda*r)).
  rewrite (ger0_norm (inner_norm_nonnegative (IP l) _)).
  have close : N k x <= r.
    by apply: ltW; move: Ux; rewrite /metric_open_ball /= inner_metric_distanceE sub0r inner_normN.
  have bound := lipschitz x 0.
  rewrite centred !subr0 in bound.
  exact: le_trans bound (ler_wpM2l Lambda0 close).
- have b0 : 0 <= Num.sqrt (k%:R:R)*Lambda := mulr_ge0 (sqrtr_ge0 _) Lambda0.
  apply: (@quadratic_norm_uniform_bound _ _ mass_eq mass0 b0 lp_D).
  apply: (@measure_almost_everywhere_mono R X mu is_mu _ _ _ differential)=> x dx.
  change (is_true (`|NH (D x)| <= Num.sqrt (k%:R:R)*Lambda)).
  rewrite (ger0_norm (inner_norm_nonnegative (@euclidean_hom_inner_productP R k l) _)).
  have bound := @norm_differential_global_lipschitz_bound R (E k) (E l) (N k) (N l)
    (hN k) (hN l) g x (D x) Lambda dx lipschitz.
  rewrite -(ler_sqr (inner_norm_nonnegative (@euclidean_hom_inner_productP R k l) _) b0)
    exprMn sqr_sqrtr ?ler0n //.
  rewrite inner_norm_sqr /euclidean_hom_inner_product.
  rewrite (hom_inner_orthonormal_sum _ _ (@coordinate_basisP R k) (@coordinate_basisP R k)
    (@euclidean_coordinate_orthonormal_family R k)).
  have count : (k%:R:R)*Lambda^+2 = \sum_(i < k) Lambda^+2.
    by rewrite sumr_const card_ord mulr_natl.
  rewrite count.
  apply: ler_sum=> i _.
  rewrite -(@inner_norm_sqr R (E l) (@euclidean_inner_product R l) (IP l) (D x (e i)))
    (ler_sqr (inner_norm_nonnegative (IP l) (D x (e i))) Lambda0).
  by move: (bound (e i)); rewrite coordinate_basis_inner_norm mulr1.
Qed.

End DecaySolutionLipschitzEnergy.
