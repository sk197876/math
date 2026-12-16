(** Kolasiński, Lemma 9.3, eq:Dk:sheets and eq:Dk:tilt.
    Use the common full-measure base of the affine selection and the
    ordinary sheet differentials to compare their actual tangent planes. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality functions reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness FiniteCoordinates EuclideanLebesgueDimensions EuclideanRectangularAdjoint EuclideanHomOperator HomSpaceTopology
  HausdorffMeasure MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP
  MeasureApproximateTangentUP
  LipschitzUP NormDifferentialUP NormOpenDomainLaws ApproximateDifferentialUP CriticalLocalDerivativeBound
  CountingMeasure CountingFinitePredicate NonnegativeSum NonnegativeSumProduct.
From Allard Require Import AllardGrassmann AllardRectifiableVarifolds AllardOrthogonalProjectors.
From Menne2010 Require Import MultiplePoints MatchingMetric AffineMultiplePoints AffineMetricSlope ActiveSheetCount
  ApproximateAffineUniqueness.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame DecaySheetCarrier DecaySheetUnion
  ComparisonSheetCarrierTangents ComparisonSheetDifferentialAgreement ComparisonSheetAffine
  ComparisonMultiplePointTranslation ComparisonSheetTiltPointwise GraphTiltProjection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonFibreTiltAlmostEverywhere.
Variables (R : realType) (m l Q : nat) (J : countType).
Local Notation k := m.+1.
Local Notation n := (k+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation HK := (@hausdorff_measure R (X n) k).
Local Notation GA := (projection_grassmann R n k).
Local Notation MP := (menne_multiple_point_space (X l) Q).
Local Notation slope := (@euclidean_operator_norm R k l).
Local Notation onorm := (@euclidean_operator_norm R n n).
Local Notation count := (@counting_measure R J).
Variables (T : GA) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variables (A W : set (X k)) (f : X k -> MP) (D : J -> set (X k)) (u : J -> X k -> X l).
Variables (v : E k -> E l) (Dv : E k -> Hom (E k) (E l)) (M : X k -> GA).
Local Notation shifted := (fun x => mk2_9_3_translate_multiple_point (-v x) (f x)).
Local Notation chart t := (fun x : X k => (j x+i (u t x):X n)).
Local Notation carrier := (@mk2_9_15_sheet_carrier R k l Q p q A f).
Local Notation active a := [set t | D t a].
Local Notation project P := (set_val P : Hom (E n) (E n)).
Local Notation graph F := (j+hom_comp i F).
Local Notation plane := (@approximate_tangent_plane R n k (measure_restrict HK carrier)).
Local Notation constants a e := (fun h => u (e h) a-v a).
Local Notation linear_parts a F := (fun h => F h-Dv a).
Local Notation gap a S := (onorm (project S-project (M a))).

Hypothesis frame : mk2_8_2_projections T p q.
Hypothesis Q0 : (0 < Q)%N.
Hypothesis A_W : A `<=` W.
Hypothesis measured_A : measure_measurable Leb A.
Hypothesis domains : forall t, D t `<=` A /\ measure_measurable Leb (D t).
Hypothesis lips : forall t, is_metric_lipschitz_bound setT (u t) (1/2).
Hypothesis support : forall t x, D t x -> menne_qpoint_support (f x) (u t x).
Hypothesis counts : forall x y, A x -> count [set t | D t x /\ u t x = y] = (menne_multiplicity (f x) y)%:R%:E.
Hypothesis smooth : forall x, W x -> has_norm_differential (N k) (N l) W v x (Dv x).
Hypothesis comparison : forall x, A x -> slope (Dv x) <= 1/2 /\
  (forall z, project (M x) z = z <-> range (graph (Dv x)) z).

Theorem mk2_9_3_actual_fibre_tilt :
  measure_almost_everywhere_on Leb A [set a |
    exists (e : 'I_Q -> J) (F : 'I_Q -> Hom (E k) (E l)) (S : 'I_Q -> GA),
      [ /\ injective e, active a = e @` setT,
        (forall h, has_approximate_differential (N l) (D (e h)) (u (e h)) a (F h)),
        menne_approximate_affine_model A shifted a (menne_affine_multiple_point (constants a e) (linear_parts a F)) &
        (forall h, partial_function_graph plane (chart (e h) a) (S h)) /\
        \sum_h (slope (F h-Dv a))^+2 <= 2*\sum_h (gap a (S h))^+2 /\
        forall r, 0 < r -> r < fine (menne_affine_metric_slope (constants a e) (linear_parts a F) (0:E k)) ->
          exists h, r < Num.sqrt (2*Q%:R)*gap a (S h) ]].
Proof.
have measure_Leb := euclidean_lebesgue_is_measure R k.
have total x : A x -> count (active x) = Q%:R%:E.
  move=> Ax.
  have [e [inj_e [image _]]] := @menne_active_sheet_count R (X l) J Q
    (active x) (fun t => u t x) (f x) (fun y => @counts x y Ax).
  rewrite image counting_measure_sum nonnegative_sum_injective_image; last first.
  - by move=> t _; rewrite lee_fin ler01.
  - by move=> a b _ _; exact: inj_e.
  by rewrite -counting_measure_sum counting_finite_whole card_ord.
have union_carrier := @mk2_9_15_sheet_carrier_is_union R k l Q J p q A f D u
  (fun t x Dx => conj ((domains t).1 x Dx) (@support t x Dx)) counts.
have tangent_prior t := @mk2_9_3_local_carrier_tangent_of_sheet R k l Q J T p q A D u (1/2) t
  frame measured_A domains lips total.
rewrite -union_carrier in tangent_prior.
have sheet_lipschitz t : is_metric_lipschitz (D t) (u t).
  exists (1/2:R); split; first by rewrite divr_gt0 ?ltr0n.
  split; first exact: (lips t).1.
  by move=> x y _ _; exact: (lips t).2 x y Logic.I Logic.I.
have affine := @mk2_9_3_active_sheet_affine_model R m l Q J A W D u f v Dv
  A_W measured_A (fun t => conj (domains t).2 (sheet_lipschitz t)) (fun x Ax y => @counts x y Ax) smooth.
pose tangent t := [set a | D t a -> exists F : Hom (E k) (E l),
  has_norm_differential (N k) (N l) setT (u t) a F /\
  measure_approximate_tangent_cone (hN n) (measure_restrict HK carrier) k (chart t a) = range (graph F)].
have almost_tangent t : measure_almost_everywhere Leb (tangent t).
  exact: (measure_almost_everywhere_on_implication Leb (D t) _).1 (tangent_prior t).
have all_tangents := @measure_almost_everywhere_countable R (X k) J Leb measure_Leb setT tangent
  (countableP _) (fun t _ => almost_tangent t).
apply/(measure_almost_everywhere_on_implication Leb A).
have all_data := measure_almost_everywhere_and measure_Leb
  ((measure_almost_everywhere_on_implication Leb A _).1 affine) all_tangents.
apply: (measure_almost_everywhere_mono measure_Leb _ all_data)=> a [models tangents] Aa.
have [e [F [injective_e active_e approx model _]]] := models Aa.
have [_ [_ [_ [_ [pj [_ [pi0 _]]]]]]] := mk2_9_2_comparison_frame frame.
have chart_injective L : injective (graph L).
  have projects b : p ((graph L) b) = b.
    by rewrite hom_addE hom_compE (linD (hom_linear p)) pj pi0 addr0.
  by move=> b c same; rewrite -(projects b) -(projects c) same.
have sheet h : exists S : GA,
    [ /\ partial_function_graph plane (chart (e h) a) S, slope (F h) <= 1/2 &
      forall z, project S z = z <-> range (graph (F h)) z ].
  have Dh : D (e h) a.
    change ((active a) (e h)); rewrite active_e.
    by exists h.
  have [L [ordinary tangent_L]] := (tangents (e h) Logic.I) Dh.
  have same := @mk2_9_3_sheet_extension_differential_agrees R m l (D (e h)) (u (e h)) (u (e h)) a
    (F h) L (fun _ _ => erefl _) (approx h) ordinary.
  rewrite -same in ordinary tangent_L.
  have [S [is_S fixed]] := @mk2_injective_range_projector R n k (graph (F h)) (chart_injective (F h)).
  pose S' := projection_grassmann_of is_S.
  exists S'; constructor; last first.
  - move=> z; exact: fixed z.
  - apply: (@hom_operator_norm_least R (E k) (E l) _ _ (IP k) (IP l) k _ (@coordinate_basisP R k)).
    - exact: (lips (e h)).1.
    apply: (@critical_local_lipschitz_differential_bound R (E k) (E l) (N k) (N l)
      (hN k) (hN l) setT setT (u (e h)) a (F h) _ ordinary (norm_full_domain_interior (N k) a)).
    move=> x y _ _; have bound := (lips (e h)).2 x y Logic.I Logic.I.
    by rewrite !inner_metric_distanceE in bound.
  apply/approximate_tangent_planeE.
  rewrite tangent_L; apply/seteqP; split=> z.
  - move=> in_range; exists z; exact: (fixed z).2 in_range.
  move=> [y <-]; apply: (fixed (S y)).1.
  exact: orthogonal_projector_idempotent is_S y.
have [S all_sheets] := choice sheet.
have [small fixed] := @comparison a Aa.
have sheet_projectors h : slope (F h) <= 1/2 /\
    (forall z, project (S h) z = z <-> range (graph (F h)) z).
  by have [_ small_F projection] := all_sheets h; split.
have [sum high] := @mk2_9_3_sheet_sum_and_fibre_tilt R k l Q T p q (M a) S (Dv a) F (constants a e)
  frame Q0 small fixed sheet_projectors.
exists e, F, S; constructor=> //; split; last exact: (conj sum high).
by move=> h; have [tangent_h _ _] := all_sheets h.
Qed.

Corollary mk2_9_3_projected_high_tilt (r : R) : 0 < r ->
  Leb ((A `&` [set a | exists b F,
      menne_approximate_affine_model A shifted a (menne_affine_multiple_point b F) /\
      r < fine (menne_affine_metric_slope b F (0:E k))]) `\`
    ((fun z : X n => (p z : X k)) @` [set z | carrier z /\ A (p z) /\
      exists S, partial_function_graph plane z S /\ r < Num.sqrt (2*Q%:R)*gap (p z) S])) = 0%E.
Proof.
move=> r0.
have measure_Leb := euclidean_lebesgue_is_measure R k.
apply: (measure_null_subset measure_Leb _ mk2_9_3_actual_fibre_tilt)=> a [[Aa [b [L [model high]]]] missing].
split=> //.
move=> [e [F [S [_ active_e _ selected [planes [_ fibre_high]]]]]].
have same := menne_approximate_affine_model_unique model selected.
have level_eq : menne_affine_quotient_level b L (0:E k) =
    menne_affine_quotient_level (constants a e) (linear_parts a F) (0:E k).
  by rewrite /menne_affine_quotient_level (funext same).
have slope_eq : menne_affine_metric_slope b L (0:E k) =
    menne_affine_metric_slope (constants a e) (linear_parts a F) (0:E k).
  by rewrite /menne_affine_metric_slope level_eq.
have [h witness] := fibre_high r r0 (ltac:(by rewrite -slope_eq)).
have Dh : D (e h) a.
  change ((active a) (e h)); rewrite active_e.
  by exists h.
have [_ [_ [_ [_ [pj [_ [pi0 _]]]]]]] := mk2_9_2_comparison_frame frame.
have projection : p (chart (e h) a) = a.
  by rewrite (linD (hom_linear p)) pj pi0 addr0.
apply: missing; exists (chart (e h) a); last exact projection.
split.
- exists a, (u (e h) a); by split; [exact Aa|split; [exact: (@support (e h) a Dh)|]].
rewrite projection; split; first exact Aa.
by exists (S h); split; [exact: planes|exact: witness].
Qed.

End ComparisonFibreTiltAlmostEverywhere.
