(** Kolasiński, Lemma 9.17, equation (dg:varifolds).
    Restrict the canonical carrier and the sheet varifolds
    over the good base in the test ball. Both comparison
    cylinders contain the resulting sheets. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanRectangularAdjoint EuclideanLebesgueDimensions MeasureUP MeasureBasic MeasureSplit MeasureFiniteClosure MeasureRestriction
  MetricClosedBalls NormMetricScaleContinuity CoveringFamilyUP LipschitzUP CountingMeasure NonnegativeSum NonnegativeSumSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds AllardSetVarifold.
From Menne2010 Require Import MultiplePoints MatchingMetric.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting HeightCylinderGeometry DecayComparisonFrame DecaySheetCarrier
  DecaySheetCanonicalComparison DecayOpenSheetCut.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayGradientCarrierComparison.
Variables (R : realType) (m l Q : nat) (J : countType).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variables (T : projection_grassmann R n m) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation pmap := (fun z : X n => (p z : X m)).
Variables (V : set GB -> \bar R) (X0 : set (X m)) (f : X m -> menne_multiple_point_space (X l) Q).
Variables (B D : J -> set (X m)) (u : J -> X m -> X l) (Lip : R).
Variables (r rho : R).
Local Notation U := (@metric_open_ball R (X m) (0:X m) r).
Local Notation A := (U `&` X0).
Local Notation N A := (@mk2_9_15_sheet_carrier R m l Q p q A f).
Local Notation w a := (fun x : X m => (j x+i (u a x):X n)).
Local Notation F a := (w a @` D a).
Local Notation F_U a := (w a @` (U `&` D a)).
Local Notation C r := (@mk2_closed_cylinder R n m T (0:X n) r r).
Local Notation whole := (fun K : set GB => nonnegative_sum setT (fun a => @set_varifold R n m (F a) K)).
Local Notation cut := (fun K : set GB => nonnegative_sum setT (fun a => @set_varifold R n m (F_U a) K)).
Local Notation V_rho := (measure_restrict V (pi @^-1` (C rho))).

Theorem mk2_9_17_gradient_carrier_comparison :
  mk2_8_2_projections T p q -> is_rectifiable_varifold V -> 0 <= Lip <= 1 -> 0 < r -> r <= rho ->
  X0 0 -> f 0=menne_repeated_point Q (0:X l) ->
  (forall x y, X0 x -> X0 y -> menne_matching_distance (f x) (f y) <= Lip*mdist x y) ->
  (forall a, D a `<=` B a /\ Leb (B a `\` D a)=0%E /\ metric_set_bounded (D a) /\ measure_measurable Leb (D a)) ->
  (forall a, is_metric_lipschitz_bound setT (u a) Lip) ->
  (forall a x, B a x -> X0 x /\ menne_qpoint_support (f x) (u a x)) ->
  (forall x y, X0 x -> @counting_measure R J [set a | B a x /\ u a x=y] = (menne_multiplicity (f x) y)%:R%:E) ->
  (forall K, (whole K <= V K)%E) -> measure_measurable Leb U -> measure_measurable Leb X0 ->
  is_metric_lipschitz_bound setT pmap 1 /\ @is_locally_rectifiable_set R n m (N A) /\
  (forall K, (@set_varifold R n m (N A) K <= V_rho K)%E) /\ (forall K, (cut K <= V_rho K)%E).
Proof.
move=> frame rect_V small r0 r_rho at_zero f0 lip domains lips support counts ordered measured_U measured_X0.
have measure_V := varifold_measure rect_V.1.
have pbound : is_metric_lipschitz_bound setT pmap 1.
  split; first exact ler01.
  move=> x y _ _; rewrite !inner_metric_distanceE mul1r -(linB (hom_linear p)).
  exact: (@menne_projection_contract R m l T p q (mk2_8_2_projections_menne frame) (x-y)).1.
have p_cont : continuous pmap.
  apply: (@metric_fixed_lipschitz_continuous R (X n) (X m) _ 1 ler01)=> x y.
  exact: pbound.2 x y Logic.I Logic.I.
have [_ [_ [_ [_ [pj [_ [pi0 _]]]]]]] := mk2_9_2_comparison_frame frame.
have projects x y : p (j x+i y)=x by rewrite (linD (hom_linear p)) pj pi0 addr0.
have carrier : N A=N X0 `&` pmap @^-1` U.
  apply/seteqP; split=> z.
  - move=> [x [y [[Ux Xx] [atom ->]]]]; split; first by exists x,y.
    by change (U (p (j x+i y))); rewrite projects.
  move=> [[x [y [Xx [atom ->]]]] Ux]; exists x,y; split; last by split.
  split; last exact Xx.
  by change (U (p (j x+i y))) in Ux; rewrite projects in Ux.
have carrier_good : N A=N X0 `&` pmap @^-1` A.
  rewrite carrier; apply/seteqP; split=> z.
  - move=> [h Ux]; split; first exact h.
    split; first exact Ux.
    have [x [y [Xx [_ coords]]]] := h.
    by change (X0 (p z)); rewrite coords projects.
  by move=> [h [Ux _]]; split.
have measured_A := @measure_measurable_intersection R (X m) Leb LM U X0 measured_U measured_X0.
have near : A `<=` metric_closed_ball (0:X m) r.
  move=> x [inside _]; exact: ltW inside.
have [rect order] := @mk2_9_15_canonical_comparison_over_base R m l Q J V T p q X0 f B D u Lip r A
  frame rect_V small r0 at_zero f0 lip domains lips support counts ordered measured_A near.
have containing : C r `<=` C rho.
  move=> z [h1 h2]; split; exact: le_trans _ r_rho.
have restrict_compare K : (measure_restrict V (pi @^-1` C r) K <= V_rho K)%E.
  apply: (@measure_mono R GB V measure_V)=> z [r_z Kz]; split; last exact Kz.
  exact: containing _ r_z.
split; first exact pbound.
split; first by rewrite carrier_good.
split.
  move=> K; rewrite carrier_good.
  have [first second] := andP (order K).
  exact: le_trans first (le_trans second (restrict_compare K)).
pose O := pmap @^-1` U.
have open_O : open O := (@continuousP (X n) (X m) _).1 p_cont U (metric_open_ball_open _ _).
have cut_eq a : F_U a=F a `&` O.
  apply/seteqP; split.
  - move=> z [x [Ux Dx] <-]; split; first by exists x.
    by change (U (p (w a x))); rewrite projects.
  move=> z [[x Dx <-] Oz]; exists x=> //; split=> //.
  by change (U (p (w a x))) in Oz; rewrite projects in Oz.
have small_carrier := @mk2_9_15_sheet_carrier_in_cylinder R m l Q T p q X0 f Lip r A
  frame small (ltW r0) at_zero f0 lip near.
have cut_small a : F a `&` O `<=` C r.
  rewrite -cut_eq; move=> z [x [Ux Dx] <-].
  apply: small_carrier; split.
  - have [Xx atom] := support a x ((domains a).1 x Dx).
    by exists x,(u a x).
  have [Xx _] := support a x ((domains a).1 x Dx).
  by change (A (p (w a x))); rewrite projects.
have dominated := @mk2_9_17_open_sheet_cut_domination R n m J (fun a => F a) O (C r) V open_O measure_V cut_small ordered.
move=> K; apply: le_trans _ (restrict_compare K).
apply: le_trans _ (dominated K).
have -> : cut K=nonnegative_sum setT (fun a => @set_varifold R n m (F a `&` O) K).
  by apply: nonnegative_sum_ext=> a _; rewrite cut_eq.
exact: lexx.
Qed.

End DecayGradientCarrierComparison.
