(** Federer (1969), 4.2.29, p. 435. The exact open current
    identity and its ambient variation for a finite sum of
    oriented blocks with disjoint original carriers. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom Bilinear GrassmannAbbreviations
  EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm HilbertFormCompactness NormDifferentialUP
  NormBoundedLinearTopology CurrentSpaces CurrentDomain CurrentEvaluation
  CurrentIntegrationCriterion CurrentRepresentableLinear CurrentOpenRestriction
  CurrentOpenRestrictionLocality CurrentSupportGeometry CurrentSupportAgreement
  CurrentLocalOpenTraceRepresentation CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws CurrentScaledVariationAndOrientation
  CurrentDisjointCarrierVariation CurrentAmbientOpenTrace CurrentSlicesUP
  NormalisedCurrentSealed TopologicalBorel ContinuousBorelPreimages
  IsotropyGroupTopology MeasureUP MeasureBasic MeasureRestriction
  MeasurePushforward PushforwardMeasurableSets MeasureScaleIntegral
  MeasureNullModification.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentOpenBlockSumVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n p : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variables W V : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Hypothesis hV : @open XT V.
Hypothesis hVW : V `<=` W.
(** Source for [block_open_interior]: the norm-domain proof of the original
  open patch, supporting
    Federer 4.2.29, pp. 434–435. *)
Local Definition block_open_interior x (hx : V x) : norm_domain_interior NX V
  x :=
  (@norm_domain_interior_neighbourhood R X NX hNX V x).2
  (open_nbhs_nbhs (conj hV hx)).
Local Notation C := (@current_space R h2 n W hW p).
Local Notation D := (@current_space R h2 n V block_open_interior p).
Local Notation restrict := (@current_open_restriction R h2 n p V W
  block_open_interior hW hVW).
Local Notation spt := (@current_support R h2 n W hW p).
Local Notation RepW := (@is_integration_representable_current R h2 n p W hW).
Local Notation RepV := (@is_integration_representable_current R h2 n p V
  block_open_interior).
Local Notation varW T hT := (@CurrentOpenAmbientVariation.value R h2 n p W hW
  T hT).
Local Notation varV T hT := (@CurrentOpenAmbientVariation.value R h2 n p V
  block_open_interior T hT).

(** Source for [current_open_block_sum_variation]: the two
    exact local equalities of Federer 4.2.29, p. 435, for
    given signed coefficients on disjoint positive blocks. *)
Theorem current_open_block_sum_variation (I : finType)
    (T : C) (hT : RepW T) (P : I -> C) (hP : forall i, RepW (P i))
    (c : I -> R) (B : I -> set X) :
  (forall i, @borel_set XT (B i) /\ B i `<=` V /\
    varW (P i) (hP i) (~` B i) = 0%E) ->
  (forall i j x, B i x -> B j x -> i = j) ->
  spt (T - \sum_i c i *: P i) `<=` W `\` V ->
  restrict T = \sum_i c i *: restrict (P i) /\
  forall A : set X,
    varW T hT (V `&` A) = \sum_i (`|c i|%:E * varW (P i) (hP i) A)%E.
Proof.
move=> hB hDisj hEq.
pose S := \sum_i c i *: P i.
have hZero : restrict (T-S) = 0.
  apply: (@current_open_restriction_annihilation R h2 n p V W
    block_open_interior hW hVW (T-S) V (@subset_refl X V)).
  split; first exact hV.
  move=> phi hSupp.
  apply: (@current_test_disjoint_support_zero R h2 n p W hW (T-S) phi).
  by move=> x hx hPhi; exact: (@hEq x hx).2 (@hSupp x hPhi).
have hCurr : restrict T = \sum_i c i *: restrict (P i).
  have eS : restrict S = \sum_i c i *: restrict (P i).
    rewrite /S linear_sum.
    apply: eq_bigr=> i _.
    exact: (linZ (hom_linear restrict) (c i) (P i)).
  have eT : restrict T = restrict S.
    rewrite (linearB restrict) in hZero.
    by move/eqP: hZero; rewrite subr_eq0=> /eqP.
  exact: eq_trans eT eS.
split; first exact hCurr.
move=> A.
pose Ri i := restrict (P i).
pose Q i := c i *: Ri i.
have hR i : RepV (Ri i) := @current_local_open_restriction_representable
  R h2 n p V W block_open_interior hW hVW (P i) (hP i).
have hQ i : RepV (Q i).
  have h := @represented_current_linear R h2 n p V block_open_interior
    (c i) (Ri i) 0 (hR i) (@represented_current_zero R h2 n p V
  block_open_interior).
  by rewrite addr0 in h.
have hS : RepV (\sum_i Q i).
  apply: big_ind.
  - exact: represented_current_zero.
  - move=> C1 C2 hC1 hC2.
    have h := @represented_current_linear R h2 n p V block_open_interior
      1 C1 C2 hC1 hC2.
    by rewrite scale1r in h.
  by move=> i _; exact: hQ i.
have hRestrict : RepV (restrict T) by rewrite hCurr.
have eTrace := @current_ambient_open_restriction_trace R h2 n p W V hW
  block_open_interior hVW T hT hRestrict.
have hTerm i E : varV (Q i) (hQ i) E = (`|c i|%:E * varW (P i) (hP i) E)%E.
  have eMu := @current_scaled_variation R h2 n p V block_open_interior
    (Ri i) (hR i) (c i) (hQ i).
  rewrite (@current_open_ambient_variation_actual R h2 n p V block_open_interior
    (Q i) (hQ i)) eMu /measure_pushforward /measure_scale.
  rewrite -[(@NormalisedCurrent.measure R h2 n p V block_open_interior (Ri i)
  (hR i))
    (@set_val XT V @^-1` E)]/(measure_pushforward (@set_val XT V)
    (@NormalisedCurrent.measure R h2 n p V block_open_interior (Ri i) (hR i))
  E).
  rewrite -(@current_open_ambient_variation_actual R h2 n p V
  block_open_interior
    (Ri i) (hR i)).
  rewrite (@current_ambient_open_restriction_trace R h2 n p W V hW
    block_open_interior hVW (P i) (hP i) (hR i)) /measure_restrict.
  congr (_ * _)%E.
  have [hBorel [hBi hNull]] := hB i.
  apply: (@measure_null_modification_value R XT (varW (P i) (hP i))
    (@current_open_ambient_variation_measure R h2 n p W hW (P i) (hP i))
    _ _ (~` B i) hNull).
  move=> x hx; have hxB : B i x by apply: contrapT.
  split; first by case.
  by move=> hxE; split=> //; exact: hBi x hxB.
have hSMeas i : measure_measurable (varV (\sum_i Q i) hS) (B i).
  pose VType := current_domain R n V.
  pose mu := @NormalisedCurrent.measure R h2 n p V block_open_interior
  (\sum_i Q i) hS.
  have hPre : @borel_set VType ((@set_val XT V) @^-1` B i).
    exact: (@continuous_borel_preimage VType XT (@set_val XT V)
      (@set_type_val_continuous XT V) (B i) (hB i).1).
  have hMeas := @current_slice_borel_set_measurable R h2 n V block_open_interior
    p (\sum_i Q i) hS _ hPre.
  rewrite (@current_open_ambient_variation_actual R h2 n p V block_open_interior
    (\sum_i Q i) hS).
  exact: (@pushforward_measurable_from_preimage R VType XT mu (@set_val XT V)
  (B i) hMeas).
have hCarried i : varV (Q i) (hQ i) (~` B i) = 0%E.
  by rewrite hTerm (hB i).2.2 mule0.
have hSum := @current_disjoint_carrier_variation R h2 n p V block_open_interior
  I Q hQ B hDisj hCarried hS hSMeas A.
have eVar : varV (restrict T) hRestrict A = varV (\sum_i Q i) hS A.
  clear eTrace.
  move: hRestrict; rewrite hCurr=> h'; by rewrite (Prop_irrelevance h' hS).
rewrite -[varW T hT (V `&` A)]/(measure_restrict (varW T hT) V A)
  -eTrace eVar hSum.
exact: eq_bigr (fun i _ => hTerm i A).
Qed.
End CurrentOpenBlockSumVariation.
