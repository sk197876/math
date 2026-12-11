(** Giusti (2003), Lemma 8.1, pp. 264–265, and Theorem 10.3, p. 352.
    Pass the uniform tangential difference quotient bound from smooth
    zero-trace tests to the weak field and its directional derivative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanLebesgueDimensions FiniteCoordinates NormMetric HilbertFormCompactness Hom
  NormClassOneUP DifferenceQuotientBasics MeasureUP MeasureRestriction MeasureIntegralUP
  PartialFunctionBasic PartialFunctionUP MeasurableFunctionUP MeasurablePostcomposition
  MeasurableGraphEquivalence MeasurableTotalNormedArithmetic
  EuclideanDistributionMeasureContext BorelFunctionBasic SummableRealFunctionUP
  EllipticSystemForms VectorDaniellHypotheses ExtendedRealOrderLimit
  RadialHolderExtensionPolar JensenLimitTopology.
From Giusti2003 Require Import TangentialDifferenceApproximation TangentialSmoothSquareBound.
From Giusti2003 Require Import TangentialDifferenceSquareBound QuadraticMeanNormLimit.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakTangentialSquareBound.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation E := (inner_metric_space hX).
Local Notation T := (inner_metric_space hY).
Local Notation W := (real_norm_metric_space hNY).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n.+1).
Local Notation normal := (@coordinate_head R n).
Local Notation U := [set x : E | 0 < normal x].
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation I f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation M f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation MW f := (is_measure_measurable_function mu (partial_function_total (f : E -> W))).
Local Notation Sq f := (fun x => (NY (f x))^+2).
Local Notation Lim z a := (extended_order_limit (fun j => (z j)%:E) a%:E).
Hypotheses (hU : measure_measurable Leb U) (hSep : is_separable_normed_space hNY).
Variables (e : X) (t : R).
Hypotheses (hE : normal e = 0) (ht : t != 0).
Local Notation Q f := (difference_quotient_dir f e t).

Theorem giusti_8_1_tangential_weak_square (u g : X -> Y)
    (u_j : nat -> X -> Y) (D_j : nat -> X -> Hom X Y)
    (a b : R) (a_j b_j d_j : nat -> R) :
  MW u -> I (Sq u) a -> M g -> I (Sq g) b ->
  (forall j, is_elliptic_system_test U (u_j j) /\
    is_norm_class_one_field NX NY setT (u_j j) (D_j j)) ->
  (forall j, MW (fun x => u_j j x-u x) /\ I (Sq (fun x => u_j j x-u x)) (a_j j)) ->
  Lim a_j 0 ->
  (forall j, M (fun x => D_j j x e) /\ I (Sq (fun x => D_j j x e)) (b_j j)) ->
  (forall j, M (fun x => D_j j x e-g x) /\ I (Sq (fun x => D_j j x e-g x)) (d_j j)) ->
  Lim d_j 0 ->
  exists c : R, M (Q u) /\ I (Sq (Q u)) c /\ 0 <= c <= b.
Proof.
move=> hu ha hg hb hSmooth hUj hAl hDj hDdiff hDl.
have inner_measurable (f : E -> Y) : MW f -> M f.
  move=> hf.
  have hi := @measurable_function_borel_postcomposition R E W T mu hm _ _
    hf (continuous_borel_function (@euclidean_distribution_norm_to_inner R k)).
  apply: (measurable_function_graph_equivalent _ hi)=> x z.
  change ((exists y : Y, f x = y /\ y = z) <-> f x = z).
  split; first by move=> [y [e1 e2]]; exact: eq_trans e1 e2.
  by move=> he; exists (f x).
have hQw := @giusti_8_1_tangential_difference_measurable R n Y NY hNY hSep e hE t u hu.
have hQ := inner_measurable _ hQw.1.
have hQj j : M (Q (u_j j)) /\ M (fun x => Q (u_j j) x-Q u x).
  have hErr := @giusti_8_1_tangential_difference_measurable R n Y NY hNY hSep e hE t
    (fun x => u_j j x-u x) (hUj j).1.
  have eQ : Q (fun x => u_j j x-u x) = fun x => Q (u_j j) x-Q u x.
    have regroup (p s q r : Y) : (p-s)-(q-r) = (p-q)-(s-r).
      by rewrite !opprB !addrA -!(addrAC _ r) addrAC.
    by apply: funext=> x; rewrite /difference_quotient_dir -scalerBr regroup.
  have hSum := @measurable_normed_total_add R E Y NY hNY mu hm _ _ hErr hQw.
  have eSum : (fun x => Q (fun y => u_j j y-u y) x+Q u x) = Q (u_j j).
    by apply: funext=> x; rewrite eQ subrK.
  rewrite eSum in hSum; rewrite eQ in hErr.
  exact: conj (inner_measurable _ hSum.1) (inner_measurable _ hErr.1).
have nonnegative f z : I (Sq f) z -> 0 <= z.
  move=> hz.
  have h := @total_integral_nonnegative R E mu (Sq f) z%:E hm
    (fun x => sqr_ge0 (NY (f x))) hz.
  by rewrite lee_fin in h.
have [c [hc _]] := @giusti_8_1_tangential_difference_square_bound R n Y NY hNY
  hSep e hE t u a hu ha.
have hSq j := @giusti_8_1_tangential_smooth_square R n k hU (u_j j) (D_j j)
  e t (b_j j) (hSmooth j).1 (hSmooth j).2 hE ht (hDj j).2.
have [c_j hcj] := choice hSq.
have [q_j [hqj hQl]] := @giusti_10_3_tangential_difference_approximation
  R n Y NY hNY hSep e hE t u u_j a_j (fun j => (hUj j).1) (fun j => (hUj j).2) hAl.
have hRootsQ := @giusti_quadratic_mean_norm_limit R E Y (@euclidean_inner_product R k) hY
  hSep mu hm (Q u) (fun j => Q (u_j j)) c c_j q_j hQ (nonnegative _ _ hc) hc
  (fun j => conj (hQj j).1 (conj (nonnegative _ _ (hcj j).1) (hcj j).1))
  (fun j => conj (hQj j).2 (conj (nonnegative _ _ (hqj j)) (hqj j))) hQl.
have hRootsD := @giusti_quadratic_mean_norm_limit R E Y (@euclidean_inner_product R k) hY
  hSep mu hm g (fun j x => D_j j x e) b b_j d_j hg (nonnegative _ _ hb) hb
  (fun j => conj (hDj j).1 (conj (nonnegative _ _ (hDj j).2) (hDj j).2))
  (fun j => conj (hDdiff j).1 (conj (nonnegative _ _ (hDdiff j).2) (hDdiff j).2)) hDl.
have hCmp j : ((Num.sqrt (c_j j))%:E <= (Num.sqrt (b_j j))%:E)%E.
  rewrite lee_fin -(ler_sqr (sqrtr_ge0 _) (sqrtr_ge0 _)) !sqr_sqrtr.
  - exact: le_trans (ler_norm _) (hcj j).2.
  - exact: nonnegative _ _ (hDj j).2.
  exact: nonnegative _ _ (hcj j).1.
have hFinal := @extended_order_limits_comparison R _ _ _ _ hRootsQ hRootsD hCmp.
rewrite lee_fin -(ler_sqr (sqrtr_ge0 _) (sqrtr_ge0 _)) !sqr_sqrtr
  ?(nonnegative _ _ hc) ?(nonnegative _ _ hb) // in hFinal.
exists c; split=> //; split=> //.
by rewrite (nonnegative _ _ hc) hFinal.
Qed.
End WeakTangentialSquareBound.
