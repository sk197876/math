(** Giusti (2003), Proposition 10.1 and Theorem 10.3. On the
    translated interior ball the compact approximants extend to
    half-space tests with the original quadratic errors. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanCoordinateSplit FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP NormRegularity NormRegularityOperations
  CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  FiniteBorelProductRestriction
  PartialFunctionBasic SummableRealFunctionUP EllipticSystemForms EllipticTestExtension.
From Giusti2003 Require Import BoundaryChartZeroTraceTest.
From Giusti2003 Require Import BoundaryTranslationPatch BoundaryTranslationTest
  BoundaryInteriorPatchGeometry BoundaryZeroExtendedField.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTranslatedApproximation.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation z := ((2*r)*:(@coordinate_basis R m ord0)).
Local Notation B := [set x : E | `|x| < r].
Local Notation U := [set x : E | NX (x-z) < r].
Local Notation inv := (fun x : X => -z+x).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation M gamma T f := (is_measure_measurable_function gamma (partial_function_total (f : E -> T))).
Local Notation d S f := (@current_map_differential R m k S f).
Local Notation SqY f := (fun x => (NY (f x))^+2).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Local Notation cut V f := (@giusti_10_1_zero_field R E V U f).
Local Notation shift V f := (cut V (fun x => f (inv x))).

Theorem giusti_10_1_translate_zero_field_moment
    (V : lmodType R) (dot : V -> V -> R) (hV : is_inner_product dot)
    (f : X -> V) a :
  M (mu B) (inner_metric_space hV) f -> I (mu B) (fun x => (inner_norm hV (f x))^+2) a ->
  M (mu half) (inner_metric_space hV) (shift V f) /\
  I (mu half) (fun x => (inner_norm hV (shift V f x))^+2) a.
Proof.
move=> hf ha.
have [hU [hUH [hUM [_ [eIm _]]]]] := @giusti_10_1_translated_interior_ball R n r r hr (lexx r).
have hCh := @giusti_10_1_translation_patch_square_field R m (-z)%R U V dot hV f a.
rewrite eIm in hCh.
have [hF hI] := hCh hf ha.
have hUM' := @measure_restrict_measurable R E Leb half U hUM.
have hExt := @giusti_10_1_zero_field_square_moment R E V dot hV (mu half) (hm half) U hUM' (fun x => f (inv x)) a.
rewrite (@measure_restrict_nested_subset R E Leb half U hUH) in hExt.
exact: hExt hF hI.
Qed.

Theorem giusti_10_1_translated_ball_approximation (u : X -> Y) (F : X -> H)
    (theta : X -> Y) a b :
  is_elliptic_system_test B theta ->
  M (mu B) YT (fun x => theta x-u x) -> I (mu B) (SqY (fun x => theta x-u x)) a ->
  M (mu B) HT (fun x => d B theta x-F x) -> I (mu B) (SqH (fun x => d B theta x-F x)) b ->
  let phi x := theta (inv x) in
  is_elliptic_system_test half phi /\
  M (mu half) YT (fun x => phi x-shift Y u x) /\ I (mu half) (SqY (fun x => phi x-shift Y u x)) a /\
  M (mu half) HT (fun x => d setT phi x-shift H F x) /\
  I (mu half) (SqH (fun x => d setT phi x-shift H F x)) b.
Proof.
move=> hTheta hY0 hA hH0 hB phi.
have [hU [hUH [hUM [_ [_ [eU _]]]]]] := @giusti_10_1_translated_interior_ball R n r r hr (lexx r).
have hPre x (hx : B (inv x)) : norm_domain_interior NX [set y : E | B (inv y)] x.
  rewrite eU; apply: hU.
  by change ([set y : E | B (inv y)] x) in hx; rewrite eU in hx.
have [hPhi hdPhi] := @giusti_10_1_translate_system_test R m k B (-z)%R hPre theta hTheta.
rewrite eU in hPhi hdPhi.
have [hClass _] := @elliptic_test_whole_extension R m k U phi hPhi.
split.
- split.
  - move=> j; exact: (@norm_class_open_restriction R X Y NX NY GX GY setT half phi j
      (fun _ _ => Logic.I) (@giusti_8_5_flat_half_space_interior R n) (hClass j)).
  have [K [hK [hKU hOff]]] := hPhi.2.
  by exists K; split=> //; split; first exact: subset_trans hKU hUH.
have hEY := @giusti_10_1_translate_zero_field_moment Y (@euclidean_inner_product R k) hY
  (fun x => theta x-u x) a hY0 hA.
have eY : shift Y (fun x => theta x-u x) = fun x => phi x-shift Y u x.
  apply: funext=> x; case: (pselect (U x))=> hx.
  - by rewrite !giusti_10_1_zero_field_on.
  have [K [_ [hKU hOff]]] := hPhi.2.
  have nx : ~ K x by move=> h; exact: hx (@hKU x h).
  have hz : phi x = 0 := hOff x nx.
  by rewrite !giusti_10_1_zero_field_off // hz subrr.
rewrite eY in hEY.
split; first exact: hEY.1.
split; first exact: hEY.2.
have hEH := @giusti_10_1_translate_zero_field_moment H (@euclidean_hom_inner_product R m k) hH
  (fun x => d B theta x-F x) b hH0 hB.
have [hOn hOff] := @elliptic_test_restricted_gradient R m k U phi hPhi.
have eH : shift H (fun x => d B theta x-F x) = fun x => d setT phi x-shift H F x.
  apply: funext=> x; case: (pselect (U x))=> hx.
  - by rewrite !giusti_10_1_zero_field_on // (@hOn x hx) (@hdPhi x hx).
  by rewrite !giusti_10_1_zero_field_off // (@hOff x hx) subrr.
by rewrite eH in hEH.
Qed.
End BoundaryTranslatedApproximation.
