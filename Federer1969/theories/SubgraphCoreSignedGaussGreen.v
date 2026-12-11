(** Federer (1969), 4.5.9(5), p. 491. The signed subgraph boundary
    and the ordinary characteristic boundary of its region have
    the same original ambient variation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm NormOpenDomainLaws NormDifferentialUP
  CurrentSpaces CurrentBoundary CurrentDegreeTransport
  CurrentIntegrationCriterion CurrentRepresentableLinear
  NormalisedCurrentSealed CurrentScaledVariationAndOrientation
  CurrentAmbientVariation CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws EuclideanCharacteristicCurrent
  MeasureScaleIntegral NormalTopSlabForm SubgraphCurrentHead
  SubgraphCurrentRegionBorel
  SubgraphCurrentBoundary.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreSignedGaussGreen.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation N := (n+1)%N.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hF := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C h m := (@current_space R h2 N setT h m).
Local Notation rep h := (@is_integration_representable_current R h2 N n setT h).
Local Notation gamma h T hT :=
  (@CurrentOpenAmbientVariation.value R h2 N n setT h T hT).
Local Notation mu h T hT := (@NormalisedCurrent.measure R h2 N n setT h T hT).
Local Notation sign := ((-1 : R)^+n).
Variable f : R_n R n -> R.
Local Notation G := (subgraph_current_region f).
Local Notation hG := (subgraph_current_region_measurable f).1.
Local Notation S := (@subgraph_current_boundary R h2 n f).

(** Source for [unsigned_boundary]:
    The characteristic boundary of the subgraph before multiplying
    by the sign in Federer 4.5.9, p. 482. The transports align the
    subgraph and Gauss–Green current domains and degrees. *)
Local Definition unsigned_boundary h (e : hF = h) : C h n :=
  @current_boundary R h2 N n setT h
    (@current_degree_transport R h2 N setT h N n.+1 (addn1 n)
      (@subgraph_current_characteristic_cast R h2 n h e G hG)).

(** Source for [unsigned_boundary_ambient]:
    The full-domain variation agrees with the ambient variation
    used by the characteristic carrier theorem in Federer
    4.5.9(5), p. 491. *)
Local Lemma unsigned_boundary_ambient h (e : hF = h) :
  forall hB : rep h (unsigned_boundary e),
  exists hT : rep hF (unsigned_boundary (erefl hF)),
    gamma h (unsigned_boundary e) hB =
    @current_ambient_variation R h2 N n (unsigned_boundary (erefl hF)) hT.
Proof.
case: h / e=> hT.
exists hT.
by rewrite current_open_ambient_variation_actual.
Qed.

(** Source for [subgraph_core_signed_characteristic_variation]:
    S is the signed characteristic boundary in Federer 4.5.9,
    p. 482. Its sign has absolute value one, so it leaves the
    original variation unchanged in the application on p. 491. *)
Theorem subgraph_core_signed_characteristic_variation (hS : rep hU S) :
  let T := @current_boundary R h2 N n setT hF
    (@current_degree_transport R h2 N setT hF N n.+1 (addn1 n)
      (@euclidean_characteristic_current R h2 N G hG)) in
  exists hT : rep hF T,
    gamma hU S hS = @current_ambient_variation R h2 N n T hT.
Proof.
pose e := Prop_irrelevance hF hU.
pose Q := unsigned_boundary e.
have hSign2 : sign * sign = 1.
  by rewrite -exprMn mulrNN mul1r expr1n.
have hSign : `|sign| = 1 by rewrite normrX normrN normr1 expr1n.
have eQ : sign *: S = Q.
  rewrite /subgraph_current_boundary /subgraph_current_region_current
    /subgraph_current_characteristic -/e -/unsigned_boundary -/Q
    scalerA hSign2 scale1r.
  by [].
have hQ : rep hU Q.
  have hZero := @represented_current_zero R h2 N n setT hU.
  have h := @represented_current_linear R h2 N n setT hU sign S 0 hS hZero.
  by rewrite addr0 eQ in h.
have eMu := @current_scaled_variation R h2 N n setT hU Q hQ sign hS.
have eMeasure : mu hU S hS = mu hU Q hQ.
  apply: funext=> B.
  have h := congr1 (fun m => m B) eMu.
  by rewrite hSign /measure_scale mul1e in h.
have eAmbient : gamma hU S hS = gamma hU Q hQ.
  by rewrite !current_open_ambient_variation_actual eMeasure.
have [hT eAmbientQ] := @unsigned_boundary_ambient hU e hQ.
exists hT; exact: eq_trans eAmbient eAmbientQ.
Qed.
End SubgraphCoreSignedGaussGreen.
