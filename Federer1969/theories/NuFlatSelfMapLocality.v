(** Federer (1969), 4.2.26, p. 432. A flat image agrees
    near a point with the original current if the map
    fixes the neighbourhood and no other point maps there. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm HilbertFormCompactness NormDifferentialUP
  LipschitzUP AlternatingZero CurrentSpaces CurrentSupportGeometry
  CurrentSupportAgreement CurrentCoefficientNorms CurrentContraction
  CurrentEvaluation CurrentScalarPlateau CurrentTestContractionSupport
  CurrentNeighbourhoodCutoff FlatCurrentsUP FlatCurrentScalarClosure
  CurrentFlatLipschitzPushforwardSealed CurrentLipschitzPushforwardUP
  CurrentFlatLipschitzCutoffAction CurrentFlatLipschitzSupportAgreement
  CurrentFlatIdentityPushforward FlatChainLocalisationTransfer
  SmoothCompactSet SmoothTestSpaces SmoothTestEvaluation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuFlatSelfMapLocality.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable V : set X.
Hypotheses (hV : @open XT V) (hVU : V `<=` U).
Variable f : X -> X.
Hypotheses (hImage : forall x, U x -> U (f x))
  (hLocal : @is_locally_metric_lipschitz R XT XT U f).
Hypotheses (hFixed : forall x, V x -> f x = x)
  (hPre : forall x, U x -> V (f x) -> V x).
Local Notation C := (@current_space R h2 n U hU m).
Local Notation Flat := (@is_flat_current R h2 n m U hU).
Local Notation spt := (@current_support R h2 n U hU m).
Local Notation action := (@current_value R h2 n U hU m).
Local Notation push := (@CurrentFlatLipschitzPushforward.value R h2 n n m
  U U hU hU f hImage hLocal).
Local Notation hId := (@flat_chain_localisation_identity_lipschitz R n U hU).
Local Notation idImage := (fun x (hx : U x) => hx).
Local Notation pushId := (@CurrentFlatLipschitzPushforward.value R h2 n n m
  U U hU hU (fun x : X => x) idImage hId).
Local Notation inc gamma := (smooth_test_inclusion
  (@current_smooth_space_laws R h2 n U hU 0%N) gamma).

(** Source for [nu_flat_self_map_local_support]: the local
    identity of the original flat image used for the open-set
    odd-modulus assertion of Federer 4.2.26, p. 432. *)
Theorem nu_flat_self_map_local_support (T : C) (hT : Flat T) :
  spt (T - push T hT) `<=` U `\` V.
Proof.
apply: (@current_support_difference_agreement R h2 n m U hU T (push T hT) V hV).
move=> phi hPhi.
pose tSpt := @current_test_support R h2 n m U hU phi.
pose K := @Build_smooth_compact_set R X NX hNX U tSpt (fun x hx => hx.1)
  (smooth_test_support_compact (@current_smooth_space_laws R h2 n U hU m) phi).
have [gamma [hGamma [O [hO [hKO [_ hOne]]]]]] :=
  @current_neighbourhood_scalar_cutoff R h2 n U hU K V hV hPhi hVU.
pose S := @current_contraction R h2 n 0%N m U hU (inc gamma) T.
have hS : Flat S := @flat_current_scalar_multiplier R h2 n m U hU gamma T hT.
have hCutoff : @is_current_lipschitz_pushforward_cutoff R h2 n n m
    U U hU hU T f phi gamma.
  move=> x hxT hxF.
  have hxV := @hPre x hxT.1 (@hPhi (f x) hxF).
  have hx : tSpt x by move: hxF; rewrite (@hFixed x hxV).
  have hNear := @open_nbhs_nbhs XT x O (conj hO (@hKO x hx)).
  by apply: (filterS _ hNear)=> z hz; exact: hOne z hz.
have hLift := @current_flat_lipschitz_pushforward_cutoff_action R h2 n n m
  U U hU hU f hImage hLocal T hT phi gamma hS hCutoff.
have hSame : push S hS = pushId S hS.
  apply: (@current_flat_lipschitz_support_agreement R h2 n n m
    U U hU hU f (fun x : X => x) hImage idImage hLocal hId S hS).
  move=> x hx; apply: hFixed.
  exact: (@hGamma x (@current_contraction_test_support_subset R h2 n
    0%N m U hU gamma T x hx)).
have eId : pushId S hS = S :=
  @current_flat_lipschitz_identity_pushforward R h2 n m U hU idImage hId S hS.
have hScalar : forall x, O x ->
    @current_smooth_value R h2 n U hU 0%N (inc gamma) x = @zero_form R X R^o 1.
  exact hOne.
rewrite hLift hSame eId /S current_contraction_evaluation.
by rewrite (@current_scalar_test_local_plateau R h2 n m U hU O
  (inc gamma) hScalar phi hKO).
Qed.
End NuFlatSelfMapLocality.
