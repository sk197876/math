(** Federer (1969), 4.5.3, p. 476. For a test supported in the
    intersection of a convex open set and one of its translates,
    the transgression path stays in the original open set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear GrassmannAbbreviations
  EuclideanInnerProduct EuclideanAdditiveGroup InnerNorm InnerConvex
  NormOpenDomainLaws NormClassZeroTopology NormRegularity NormMetric
  HilbertFormCompactness FiniteCoordinates ExteriorGrading FiniteExteriorPowers
  AlternatingForms
  EuclideanLebesgueDimensions EuclideanCharacteristicCurrent
  EuclideanCharacteristicTranslation CurrentSpaces CurrentBoundary
  CurrentPointEvaluation CurrentSupportGeometry CurrentTranslations
  CurrentAmbientVariation CurrentIntegrationCriterion SmoothTestEvaluation
  SmoothCompactSet RealMetricBackground MeasureUP MeasureBasic
  MeasureRestriction RadonMeasureUP SubgraphCoreTranslationTrace
  SubgraphCoreCharacteristicTranslation SubgraphCoreOpenVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphCoreLensOverlap.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable m : nat.
Local Notation n := m.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation bd := (@current_boundary R h2 n m Full hFull).
Local Notation tv := (@current_test_value R h2 n Full hFull n).
Local Notation tspt := (@current_test_support R h2 n n Full hFull).
Local Notation hE := (@current_smooth_space_laws R h2 n Full hFull n).
Local Notation Char A hA := (@euclidean_characteristic_current R h2 n A hA).
Local Notation gamma d S hS := (@current_ambient_variation R h2 n d S hS).
Local Notation I := (`[0, 1] : set (real_line_metric R)).

Variable E : set X.
Hypothesis hEmeas : measure_measurable L E.
Local Notation T := (Char E hEmeas).
Hypothesis hB : @is_integration_representable_current R h2 n m
  Full hFull (bd T).
Local Notation perimeter := (gamma m (bd T) hB).

(** Source for [subgraph_core_convex_translation_overlap]: compare
    the opposite phases at the two ends of a translation segment in
    a convex open set, using Federer 4.1.9, p. 363. The interior
    location of the whole segment gives the local variation needed
    for 4.5.3, p. 476. *)
Theorem subgraph_core_convex_translation_overlap (W : set XT) (z : X) (s : R) :
  open W -> is_inner_convex W -> 0 < s -> NX z <= s ->
  (L [set x | W x /\ W (x+z)%R /\
      ((E x /\ ~ E (x+z)%R) \/ (E (x+z)%R /\ ~ E x))] <=
    s%:E * perimeter W)%E.
Proof.
move=> hW hConv hs hz.
pose tau (x : XT) : XT := @euclidean_translation R n z x.
pose V : set XT := [set x | W x /\ W (x+z)].
have hV : open V.
  have -> : V = W `&` (tau @^-1` W).
    apply / seteqP; split=> x; by rewrite /= /tau /euclidean_translation addrC.
  have hPre : open (tau @^-1` W).
    apply: (@open_comp XT XT tau W); last exact: hW.
    move=> x _.
    exact: (@norm_class_zero_continuous_at R X X NX NX hNX hNX Full tau x
      (norm_class_continuous (@current_translation_smooth R n z 0%N))
      Logic.I).
  exact: openI hW hPre.
pose F := (@euclidean_translation R n (-z)) @` E.
pose hF := @characteristic_translation_image_measurable R n (-z) E hEmeas.
have hShift : @current_translation_pushforward R h2 n n (-z) T = Char F hF.
  exact: (@characteristic_current_translation R h2 n n (-z) E hEmeas
    (e_lambda (@coordinate_basis R n) (ord_tuple n))).
have [hD hEq] := @subgraph_core_characteristic_difference R h2 m F E hF hEmeas.
have hUpper : (gamma n (Char F hF - T) hD V <= s%:E * perimeter W)%E.
  apply: (@subgraph_core_open_variation_test_bound R h2 n n (Char F hF - T)
    hD V _ hV).
  move=> phi hSupport hNorm.
  pose K := @Build_smooth_compact_set R X NX hNX Full (tspt phi)
    (fun _ _ => Logic.I) (smooth_test_support_compact hE phi).
  have hOff x : ~ smooth_compact_carrier K x -> tv phi x = 0.
    move=> hx; apply: contrapT=> hNonzero; apply: hx.
    split; first exact: Logic.I.
    exact: (@subset_closure XT _ x hNonzero).
  have hPath x t : I t -> smooth_compact_carrier K (x + t *: (-z)) -> W x.
    move=> ht hy.
    pose y := x + t *: (-z).
    have [hY hYZ] := hSupport y hy.
    have /andP [ht0 ht1] : (0 <= t) && (t <= 1)
      by move: ht; rewrite /= in_itv.
    have h := @hConv y (y+z) hY hYZ t ht0 ht1.
    have e : (1-t) *: y + t *: (y+z) = x.
      have eY : (1-t) *: y + t *: y = y.
        by rewrite -scalerDl subrK scale1r.
      rewrite (scalerDr t y z) (addrA ((1-t) *: y) (t *: y) (t *: z)).
      by rewrite eY /y scalerN subrK.
    by rewrite e in h.
  have hMW : measure_measurable perimeter W.
    exact: (radon_open_measurable
      (@current_ambient_variation_laws R h2 n m (bd T) hB).2 hW).
  have hNormZ : NX (-z) <= s by rewrite inner_normN.
  have hBound := @subgraph_core_translation_top_test_estimate_on R h2 m
    (-z) s hs hNormZ K phi hOff hNorm T hB W hMW hPath.
  pose evaluate := @current_point_evaluation R h2 n n Full hFull phi.
  change ((`|evaluate (Char F hF - T)|%:E <= s%:E * perimeter W)%E).
  by rewrite (linB (hom_linear evaluate)) -hShift; exact: hBound.
apply: le_trans _ hUpper.
rewrite hEq /measure_restrict.
apply: (measure_mono hm) => x [hx [hWxz hOpp]].
split; last exact: (conj hx hWxz).
rewrite /F characteristic_translation_image_as_preimage /=
  /euclidean_translation opprK (addrC z x).
by case: hOpp=> h; [right|left].
Qed.

End SubgraphCoreLensOverlap.
