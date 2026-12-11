(** Federer (1969), 4.2.26, pp. 430 and 432. Uniqueness of
    the rectifiable representative at odd modulus on the original
    open domain. The ambient identity inclusion preserves the
    ordinary variation of every compact rectifiable representative. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet
  CurrentSpaces CurrentMassSealed CurrentFiniteMassRepresentation
  CurrentIntegrationCriterion CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws CurrentOpenRestrictionVariation
  NormalisedCurrentSealed MeasurePushforward CurrentOpenRestriction
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentLipschitzCompactImage FlatChainLocalisationTransfer
  FlatCurrentsUP IntegralCurrentClassesUP IntegralCurrentInclusions
  IntegralCurrentUnionInclusions
  RectifiableCurrentBasic RectifiableCurrentPushforward
  FlatChainsModNuCongruence NuRepresentativeDefinition NuRepresentativeOdd
  NuSubmanifoldOpenPush.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuRepresentativeOddOpen.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n U hU m).
Local Notation Flat := (@is_flat_current R h2 n m U hU).
Local Notation Bal nu := (@nu_representative R h2 n U hU nu m).
Local Notation BalF nu := (@nu_representative R h2 n Full hFull nu m).
Local Notation Cong nu := (@nu_congruent R h2 n U hU nu m).
Local Notation hLocal := (@flat_chain_localisation_identity_lipschitz R n U hU).
Local Notation recU := (@current_open_restriction R h2 n m U Full hU hFull
  (fun _ _ => I)).
Local Notation Inc T hT := (@CurrentFlatLipschitzPushforward.value
  R h2 n n m U Full hU hFull id (fun _ _ => I) hLocal T hT).
Local Notation Rep W hW := (@is_integration_representable_current R h2 n m W
  hW).
Local Notation Var W hW T hT :=
  (@CurrentOpenAmbientVariation.value R h2 n m W hW T hT).

(** Source for [nu_representative_inclusion_preserves_bound]:
    the ambient inclusion preserves both the ordinary current on U
    and its variation, using 4.1.13, 4.1.14 and 4.1.24. This transfers
    the representative bound in 4.2.26, pp. 430 and 432. *)
Local Lemma nu_representative_inclusion_preserves_bound nu (T : C) (hT : Flat
  T) :
  Bal nu T -> recU (Inc T hT) = T /\ BalF nu (Inc T hT).
Proof.
move=> [hR [hP hBound]].
have [K hK] := hR.
pose Q := Inc T hT.
have hRecover : recU Q = T :=
  @flat_chain_localisation_push_restriction R h2 n U Full hU hFull
    (fun _ _ => I) m T hT.
have hQR : @is_rectifiable_current R h2 n Full hFull m Q.
  exists (@current_lipschitz_compact_image R n n U Full hU id
    (fun _ _ => I) hLocal K).
  exact: (@rectifiable_current_lipschitz_pushforward R h2 n n m U Full
    hU hFull id (fun _ _ => I) hLocal K T hT hK).
have hQU : @current_support R h2 n Full hFull m Q `<=` U.
  move=> x hx.
  have [y hy <-] := @current_flat_lipschitz_pushforward_support R h2 n n m
    U Full hU hFull id (fun _ _ => I) hLocal T hT x hx.
  apply: (@smooth_compact_in_domain R X NX hNX U K y).
  exact: (@rectifiable_current_support R h2 n m U hU K T hK y hy).
have hQ := @current_finite_mass_representation R h2 n m Full hFull Q
  (rectifiable_current_is_flat_finite_mass hQR).2.
have hRest : Rep U hU (recU Q) by rewrite hRecover.
have eMu := @current_neighbourhood_variation_pushforward R h2 n m U Full
  hU hFull (fun _ _ => I) Q hQ hQU hRest.
have eVar : Var Full hFull Q hQ = Var U hU (recU Q) hRest.
  rewrite !current_open_ambient_variation_actual -eMu /measure_pushforward.
  by [].
have hVarRecover (P : C) (hP0 : Rep U hU P) : P = T ->
    Var U hU P hP0 = Var U hU T hP.
  move=> e; subst P.
  by rewrite (Prop_irrelevance hP0 hP).
split; first exact hRecover.
split; first exact hQR.
exists hQ; rewrite eVar (hVarRecover _ hRest hRecover).
exact hBound.
Qed.

(** Source for [federer_4_2_26_odd_representatives_unique_open]:
    the odd-modulus uniqueness on p. 432, for the open domain
    in the definition of a representative on p. 430. *)
Theorem federer_4_2_26_odd_representatives_unique_open k (S T : C) :
  Bal k.*2.+1 S -> Bal k.*2.+1 T -> Cong k.*2.+1 S T -> S = T.
Proof.
move=> hS hT hC.
have [hSF _] := rectifiable_current_is_flat_finite_mass hS.1.
have [hTF _] := rectifiable_current_is_flat_finite_mass hT.1.
have [eS hSB] := nu_representative_inclusion_preserves_bound hSF hS.
have [eT hTB] := nu_representative_inclusion_preserves_bound hTF hT.
have hEq := @nu_submanifold_open_push_congruent R h2 n n k.*2.+1
  U Full hU hFull id (fun _ _ => I) hLocal m S T hSF hTF
  (rectifiable_current_is_integral_flat hS.1)
  (rectifiable_current_is_integral_flat hT.1) hC.
have e := @federer_4_2_26_odd_representatives_unique R h2 n m k
  (Inc S hSF) (Inc T hTF) hSB hTB hEq.
by rewrite -eS -eT e.
Qed.
End NuRepresentativeOddOpen.
