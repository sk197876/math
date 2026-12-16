(** Kolasiński, Lemma 9.3. The graph of a sheet with slope L
    has Lipschitz bound sqrt(1+L^2). Count the sheets over each
    base point to bound the Hausdorff mass of their union. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality functions reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanRectangularAdjoint EuclideanLebesgueDimensions EuclideanHausdorffLebesgue LipschitzUP
  HausdorffMeasure HausdorffLipschitzImages MeasureUP MeasureBasic MeasureRestriction MeasureIndexedCover
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralGraphEquivalence MeasureSubsetConstantIntegral
  MeasureFiniteClosure PartialFunctionUP PartialFunctionBasic PartialZeroExtension CountingMeasure
  CharacteristicFunctionUP NonnegativeSum NonnegativeSumSupport NonnegativeSumScale SummableRealFunctionUP.
From Allard Require Import AllardGrassmann.
From MK2 Require Import Section8LemmaSetting Section8GradientPointwise DecayComparisonFrame DecaySheetMultiplicityIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonSheetCarrierMass.
Variables (R : realType) (k l Q : nat) (J : countType).
Local Notation n := (k+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation HK := (@hausdorff_measure R (X n) k).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation projection := (fun z : X n => (p z : X k)).
Variable Lip : R.
Local Notation c := (Num.sqrt (1+Lip^+2)).
Local Notation chart u := (fun x : X k => (j x+i (u x):X n)).

Lemma mk2_9_3_sheet_chart_lipschitz (u : X k -> X l) :
  mk2_8_2_projections T p q -> is_metric_lipschitz_bound setT u Lip ->
  is_metric_lipschitz_bound setT (chart u) c.
Proof.
move=> frame [Lip0 bound].
have [_ [_ [_ [_ [jp [iq [pi0 [qj0 _]]]]]]]] := mk2_9_2_comparison_frame frame.
split; first exact: sqrtr_ge0.
move=> x y _ _.
pose z := chart u x-chart u y.
have px : p z = x-y by rewrite /z (linB (hom_linear p)) !(linD (hom_linear p)) !jp !pi0 !addr0.
have qx : q z = u x-u y by rewrite /z (linB (hom_linear q)) !(linD (hom_linear q)) !qj0 !iq !add0r.
rewrite !inner_metric_distanceE -/z.
rewrite -(ler_sqr (inner_norm_nonnegative (IP n) _) (mulr_ge0 (sqrtr_ge0 _) (inner_norm_nonnegative (IP k) _)))
  exprMn sqr_sqrtr ?addr_ge0 ?sqr_ge0 //.
rewrite (mk2_8_2_pythagoras z frame).1 px qx mulrDl mul1r lerD2l -exprMn.
rewrite (ler_sqr (inner_norm_nonnegative (IP l) _) (mulr_ge0 Lip0 (inner_norm_nonnegative (IP k) _))).
by have h := bound x y Logic.I Logic.I; rewrite !inner_metric_distanceE in h.
Qed.

Variables (A : set (X k)) (D : J -> set (X k)) (u : J -> X k -> X l).
Local Notation C := (\bigcup_j (chart (u j) @` D j)).
Local Notation count := (@counting_measure R J).

Theorem mk2_9_3_sheet_carrier_mass_bound (B : set (X k)) :
  mk2_8_2_projections T p q -> measure_measurable Leb A -> measure_measurable Leb B ->
  (forall j, D j `<=` A /\ measure_measurable Leb (D j)) ->
  (forall j, is_metric_lipschitz_bound setT (u j) Lip) ->
  (forall x, A x -> count [set j | D j x] = Q%:R%:E) ->
  (HK (C `&` (projection @^-1` B)) <= (c^+k)%:E*Q%:R%:E*Leb (A `&` B))%E.
Proof.
move=> frame measured_A measured_B domains lips multiplicity.
have measure_H := @hausdorff_measure_is_measure R (X n) k.
have measure_Leb := euclidean_lebesgue_is_measure R k.
have [_ [_ [_ [_ [pj [_ [pi0 _]]]]]]] := mk2_9_2_comparison_frame frame.
have base j x : p (chart (u j) x) = x by rewrite (linD (hom_linear p)) pj pi0 addr0.
have covered : C `&` (projection @^-1` B) `<=` \bigcup_j (chart (u j) @` (B `&` D j)).
  move=> z [[j _ [x Dx <-]] Bx]; exists j=> //; exists x=> //.
  split; last exact Dx.
  by change (B (p (chart (u j) x))) in Bx; rewrite base in Bx.
have cover := @measure_indexed_cover R (X n) J HK measure_H _ setT
  (fun j => chart (u j) @` (B `&` D j)) (countableP _) covered.
have upper := le_trans cover (nonnegative_sum_mono (fun j _ => @hausdorff_lipschitz_image_bound R (X k) (X n)
  (chart (u j)) c k (mk2_9_3_sheet_chart_lipschitz frame (lips j)) (B `&` D j))).
have upper' : (HK (C `&` (projection @^-1` B)) <=
    nonnegative_sum setT (fun j => (c^+k)%:E*Leb (B `&` D j)))%E.
  apply: le_trans upper _; apply: nonnegative_sum_mono=> j _.
  by rewrite (euclidean_hausdorff_spherical_lebesgue (B `&` D j)).1.
have scale0 : 0 <= c^+k := exprn_ge0 _ (sqrtr_ge0 _).
have measure_B := measure_restrict_is_measure measure_Leb B.
have sum_integral := @mk2_9_15_sheet_multiplicity_integral R (X k) Leb J D B
  measure_Leb (fun j => (domains j).2).
have const_integral := @measure_nonnegative_constant_subset_integral R (X k) (measure_restrict Leb B) A
  Q%:R%:E measure_B (@measure_restrict_measurable R (X k) Leb B A measured_A) (ltac:(by rewrite lee_fin ler0n)).
have value : nonnegative_sum setT (fun j => Leb (B `&` D j)) = (Q%:R%:E*Leb (B `&` A))%E.
  apply: measure_integral_unique sum_integral _.
  apply: (measure_integral_graph_equivalent _ const_integral)=> x a.
  rewrite partial_function_zero_extension_graph.
  change (((A x /\ Q%:R%:E = a) \/ (~ A x /\ a = 0%E)) <-> count [set j | D j x] = a).
  case: (pselect (A x))=> Ax.
  - rewrite (multiplicity x Ax); split.
    + by move=> [[_ ->]|[outside _]]; last by exfalso; exact: outside Ax.
    by move=> eq; left.
  have empty : [set j | D j x] = set0.
    by apply/seteqP; split=> j // Dx; exfalso; exact: Ax ((domains j).1 x Dx).
  rewrite empty (measure_empty (counting_measure_is_measure R J)).
  split; first by move=> [[inside _]|[_ ->]]; first by exfalso; exact: Ax inside.
  by move=> <-; right.
apply: le_trans upper' _.
rewrite (@nonnegative_sum_scale R J setT _ (c^+k) scale0
  (fun j _ => @measure_nonnegative R (X k) Leb measure_Leb (B `&` D j))) value.
by rewrite muleA (setIC A B).
Qed.

End ComparisonSheetCarrierMass.
