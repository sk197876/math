(** Federer (1969), 4.3.19, p. 460. A compact analytic
    ball cut in an open domain extends to an analytic chain
    on the whole space. The identity inclusion preserves
    the compact integral class of 4.2.28, p. 433. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  CurrentSpaces CurrentBoundary CurrentSupportGeometry CurrentOpenRestriction
  FlatCurrentsUP CurrentLocallyFlatBoundary FlatChainLocalisation FlatChainLocalisationTransfer
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzPushforwardBoundary CurrentFlatLipschitzTargetNeighbourhood
  CurrentFlatIdentityPushforward SliceIntegralOpenClasses CurrentLipschitzCompactImage IntegralCurrentClassesUP
  IntegralCurrentInclusions IntegralCurrentUnionInclusions IntegralCurrentLocalClasses
  AnalyticSetLocalDepth AnalyticChainUP AnalyticChainGroup AnalyticChainBlockCurrentGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticChainCompactExtension.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun x : X => fun _ : True => @norm_full_domain_interior R X N x).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior N U x.
Local Notation Range := (fun (x : X) (_ : U x) => (Logic.I : True)).
Local Notation idX := (fun x : X => x).
Local Notation C m := (@current_space R h2 n U hU m).
Local Notation G m := (@current_space R h2 n Full hFull m).
Local Notation spt m := (@current_support R h2 n U hU m).
Local Notation spg m := (@current_support R h2 n Full hFull m).
Local Notation Ana m := (@is_analytic_chain R h2 n U hU m).
Local Notation AnaG m := (@is_analytic_chain R h2 n Full hFull m).
Local Notation Int m := (@is_integral_current R h2 n U hU m).
Local Notation Flat m := (@is_flat_current R h2 n m U hU).
Local Notation res m := (@current_open_restriction R h2 n m U Full hU hFull Range).
Local Notation hId := (@flat_chain_localisation_identity_lipschitz R n U hU).
Local Notation Ext m P hp := (@CurrentFlatLipschitzPushforward.value R h2 n n m
  U Full hU hFull idX Range hId P hp).

(** Source for [analytic_extension_support]: supporting step for the compact
    analytic germ in the proof of Federer 4.3.19, p. 460, and the analytic
    chain conditions of 4.2.28, p. 433. *)
Local Lemma analytic_extension_support m (P : C m) (hp : Flat m P) :
  spg m (Ext m P hp) `<=` spt m P.
Proof.
move=> x /(@current_flat_lipschitz_pushforward_support R h2 n n m U Full hU hFull
  idX Range hId P hp) [y hy <-].
exact hy.
Qed.

(** Source for [analytic_extension_depth]: supporting step for the compact
    analytic germ in the proof of Federer 4.3.19, p. 460, and the analytic
    chain conditions of 4.2.28, p. 433. *)
Local Lemma analytic_extension_depth m (P : C m) (hp : Flat m P) :
  (forall x, spt m P x -> (@analytic_set_local_depth R n (spt m P) x <= m)%N) ->
  forall x, spg m (Ext m P hp) x -> (@analytic_set_local_depth R n (spg m (Ext m P hp)) x <= m)%N.
Proof.
move=> hP x hx.
have hSub := @analytic_extension_support m P hp.
exact: (leq_trans (@analytic_block_local_depth_mono R n _ _ x hSub) (@hP x (hSub x hx))).
Qed.

(** Source for [analytic_chain_compact_extension]: the analytic
    chain used for the blowup in Federer 4.3.19, p. 460.
    The support and boundary depth bounds of 4.2.28, p. 433,
    transfer through the identity inclusion. *)
Theorem analytic_chain_compact_extension m (P : C m) : Ana m P -> Int m P ->
  exists Q : G m, AnaG m Q /\ spg m Q `<=` spt m P /\ res m Q = P.
Proof.
move=> hAna hInt.
have hp : Flat m P := (rectifiable_current_is_flat_finite_mass (integral_current_is_rectifiable hInt)).1.
pose Q := Ext m P hp.
exists Q; split; last first.
  split; first exact: analytic_extension_support.
  have h := @current_flat_lipschitz_target_neighbourhood_restriction R h2 n n m
    U U Full hU hU hFull idX (fun _ hx => hx) Range Range hId P hp.
  rewrite /Q h.
  exact: current_flat_lipschitz_identity_pushforward.
split.
- have [K hK] := hInt.
  have hi := @slice_integral_open_push_integral R h2 n U hU K m P hp hK.
  have hI : @is_integral_current R h2 n Full hFull m Q.
    exists (@current_compact_index_in_open R n U Full K (fun _ _ => Logic.I)).
    exact hi.
  exact: (locally_rectifiable_current_is_integral_flat
    (global_rectifiable_current_is_local (integral_current_is_rectifiable hI))).
- have [_ hDepth _] := hAna.
  exact: (@analytic_extension_depth m P hp hDepth).
- rewrite /Q; clear Q.
  move: hAna; clear hInt.
  case: m P hp=> [|j] P hp [_ _ hDepth] //=.
  pose B := @current_boundary R h2 n j U hU P.
  pose hB := @flat_current_boundary R h2 n j U hU P hp.
  rewrite (@current_flat_lipschitz_pushforward_boundary R h2 n n j U Full hU hFull
    idX Range hId P hp hB).
  exact: (@analytic_extension_depth j B hB hDepth).
Qed.
End AnalyticChainCompactExtension.
