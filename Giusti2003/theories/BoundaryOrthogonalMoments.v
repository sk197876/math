(** Giusti (2003), section 8.5 and Theorem 10.3. Orthogonal
    coordinates preserve the quadratic moments of the fields and
    of the transformed weak gradients. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  OrthogonalMaps InnerNorm InnerMetric InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric Hom
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  MeasurePushforward PushforwardMeasurabilityTransfer MeasurableGraphEquivalence
  PartialFunctionBasic MeasurableTotalBasic SummableRealFunctionUP.
From Giusti2003 Require Import BoundaryMeasurableComposition.
From Giusti2003 Require Import BoundaryOrthogonalPatchIntegral BoundaryOrthogonalForm.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryOrthogonalMoments.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable Q : Hom X X.
Hypothesis hQ : is_orthogonal_map dot dot (hom_as_linear Q).
Local Notation q := (hom_as_linear Q : E -> E).
Variable U : set E.
Local Notation V := (q @` U).
Local Notation mu := (measure_restrict Leb U).
Local Notation nu := (measure_restrict Leb V).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation M gamma T f := (is_measure_measurable_function gamma (partial_function_total (f : E -> T))).

Theorem giusti_10_3_orthogonal_square_pullback
    (Y : lmodType R) (dotY : Y -> Y -> R) (hY : is_inner_product dotY)
    (u : E -> Y) a :
  M nu (inner_metric_space hY) u -> I nu (fun x => (inner_norm hY (u x))^+2) a ->
  M mu (inner_metric_space hY) (fun x => u (Q x)) /\
  I mu (fun x => (inner_norm hY (u (Q x)))^+2) a.
Proof.
move=> hu ha.
have emu := @giusti_10_3_orthogonal_patch_pushforward R m (hom_as_linear Q) hQ U.
have hi := @orthogonal_map_injective R X X dot dot hX hX (hom_as_linear Q) hQ.
have h0 : M (measure_pushforward q mu) (inner_metric_space hY) u by rewrite emu.
have hh := @measurable_function_pushforward_precompose R E E (inner_metric_space hY)
  q mu (partial_function_total u) hi h0.
split.
- apply: (@measurable_function_graph_equivalent R E (inner_metric_space hY) mu _ _ _ hh)=> x z.
  exact: iff_refl.
exact: (@giusti_10_3_orthogonal_patch_integral R m (hom_as_linear Q) hQ U _ a%:E).2 ha.
Qed.

Variable k : nat.
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation HT := (inner_metric_space hH).
Local Notation HD := (inner_metric_space (@euclidean_hom_inner_productP R m m)).
Local Notation FQ F := (fun x => hom_comp (F (Q x)) Q).

Theorem giusti_10_3_orthogonal_gradient_square (F : X -> H) a :
  M nu HT F -> I nu (fun x => (NH (F x))^+2) a ->
  M mu HT (FQ F) /\ I mu (fun x => (NH (FQ F x))^+2) a.
Proof.
move=> hF ha.
have [hMeas hInt] := @giusti_10_3_orthogonal_square_pullback H
  (@euclidean_hom_inner_product R m k) hH F a hF ha.
have hQm := @measurable_total_constant R E HD mu hm Q.
split.
- exact: (@giusti_8_5_measurable_hilbert_composition R E m m k mu hm
    (fun x => F (Q x)) (fun _ => Q) hMeas hQm).
have eF : (fun x => (NH (FQ F x))^+2) = fun x => (NH (F (Q x)))^+2.
  by apply: funext=> x; rewrite (@giusti_10_3_orthogonal_gradient_norm R m k Q hQ).
by rewrite eF.
Qed.
End BoundaryOrthogonalMoments.
