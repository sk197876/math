(** Federer (1969), 4.1.31(2), pp. 389–390, and 4.2.26, p. 432.
    The relative extraneous-support and boundary hypotheses in the
    original open U provide the local balanced constancy patches. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom IntegralCurrentUnionInclusions
  GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  NormBoundedLinearTopology HilbertFormCompactness CurrentSpaces CurrentBoundary
  CurrentBoundarySupport CurrentSupportAgreement CurrentCoefficientNorms
  IntegralCurrentClassesUP IntegralCurrentInclusions
  FlatChainLocalisationTransfer FlatChainsModNuCongruence
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBoundary
  EuclideanSubmanifoldUP SubmanifoldConstancyPatchUP
  NuRepresentativeDefinition NuSubmanifoldLocalSupport NuSubmanifoldOpenPush
  NuSubmanifoldOpenInclusion NuSubmanifoldLocalLift NuSubmanifoldBalancedPatch.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldOpenPatch.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j nu : nat.
Local Notation m := j.+1.
Local Notation X d := (R_n R d).
Local Notation NX d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hNX d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation XT d := (real_norm_metric_space (hNX d)).
Local Notation F d := (@setT (X d)).
Local Notation hF d := (fun (x : X d) (_ : True) =>
  @norm_full_domain_interior R (X d) (NX d) x).
Local Notation C d h := (@current_space R h2 d (F d) h m).
Local Notation Bal d h := (@nu_representative R h2 d (F d) h nu m).
Local Notation bd d h := (@current_boundary R h2 d j (F d) h).
Local Notation spt d h p := (@current_support R h2 d (F d) h p).
Local Notation sptNu d h p := (@nu_support R h2 d (F d) h nu p).
Local Notation VT :=
  (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Hypothesis hTop : forall (P : C m (hF m)) (x : X m),
  Bal m (hF m) P -> ~ sptNu m (hF m) j (bd m (hF m) P) x ->
  ~ spt m (hF m) j (bd m (hF m) P) x.
Variable U : set (XT n).
Hypothesis hU : forall x, U x -> norm_domain_interior (NX n) U x.
Local Notation Id := (fun (x : X n) => x).
Local Notation hId := (fun (x : X n) (_ : U x) => (Logic.I : True)).
Local Notation lId := (@flat_chain_localisation_identity_lipschitz R n U hU).
Local Notation Inc p := (@CurrentFlatLipschitzPushforward.value R h2 n n p
  U (F n) hU (hF n) Id hId lId).
Local Notation LocalSupport p :=
  (@nu_local_integral_flat_support R h2 n nu U hU p).
Local Notation LocalLift := (@nu_submanifold_local_lift R h2 n nu m U hU).
Variable T : @current_space R h2 n U hU m.
Variable B : set (XT n).
Hypothesis hBU : B `<=` U.
Hypothesis hB : @is_euclidean_submanifold R n m 1%N B.
Hypothesis hLocal : @is_locally_integral_flat_current R h2 n U hU m T.
Hypothesis hExt : @closed (subspace U) (LocalSupport m T `\` B).
Hypothesis hBd :
  LocalSupport j (@current_boundary R h2 n j U hU T) `<=` U `\` B.

(** Source for [nu_submanifold_open_balanced_patch_exists]:
    The p. 390 ordinary constancy patch of a local balanced lift
    on the actual original manifold. Its local comparison with T
    holds on the whole carrier of the patch. *)
Theorem nu_submanifold_open_balanced_patch_exists b (hb : B b) :
  (0 < nu)%N ->
  exists (S : C n (hF n)) (Q : set (XT n)) (p : R)
    (eta : set_type Q -> VT), Bal n (hF n) S /\
    spt n (hF n) m S `<=` U /\ (forall x, Q x -> LocalLift T S x) /\
    @is_submanifold_constancy_patch R h2 n j (F n) (hF n) B S b Q p eta.
Proof.
move=> hNu.
have hbU := @hBU b hb.
have [P [hPI hAt]] := @hLocal b hbU.
have [W [hW [hBW [hWU hAgree]]]] :=
  @current_agreement_near_point R h2 n m U hU T P b hbU hAt.
have hNear := @current_support_difference_agreement R h2 n m U hU T P
  W hW hAgree.
have [D hD eD] := (@closed_subspaceP (XT n) U _).1 hExt.
pose V : set (XT n) := W `&` ~` D.
have hV : @open (XT n) V := openI hW (closed_openC hD).
have hbV : V b.
  split; first exact hBW.
  move=> hbD; have hBad : (D `&` U) b by split.
  rewrite eD in hBad.
  exact: (hBad.1.2 hb).
pose hPF := integral_flat_current_is_flat hPI.
pose G := Inc m P hPF.
have hGI := @nu_submanifold_open_push_integral_flat R h2 n n
  U (F n) hU (hF n) Id hId lId m P hPF hPI.
have hSup : sptNu n (hF n) m G `&` V `<=` B.
  move=> x [hXG [hxW hxD]].
  have hxU := @hWU x hxW.
  have hXP := (@nu_submanifold_open_inclusion_modular_support R h2 n nu m
    U hU P hPF x hPI hxU).1 hXG.
  have hXNear : ~ @current_support R h2 n U hU m (T - P) x.
    exact: (fun h => (@hNear x h).2 hxW).
  have hT := (@nu_local_integral_flat_support_germ R h2 n nu U hU m T P
    x hxU hPI hXNear).2 hXP.
  apply: contrapT=> hNot; apply: hxD.
  have hBad : ((LocalSupport m T `\` B) `&` U) x
    by split; first split.
  by move: hBad; rewrite -eD => hxBad; exact hxBad.1.
have hBG0 : ~ sptNu n (hF n) j (bd n (hF n) G) b.
  have hBI := nu_global_boundary_integral_flat hPI.
  have hBF := integral_flat_current_is_flat hBI.
  rewrite (@current_flat_lipschitz_pushforward_boundary R h2 n n j
    U (F n) hU (hF n) Id hId lId P hPF hBF) => hBG.
  have hBP := (@nu_submanifold_open_inclusion_modular_support R h2 n nu j
    U hU (@current_boundary R h2 n j U hU P) hBF b hBI hbU).1 hBG.
  have hbB := (@nu_local_integral_flat_boundary_support_germ R h2 n nu U hU
    j T P b hbU hPI hAt).2 hBP.
  exact: (@hBd b hbB).2 hb.
have [S [Q [p [eta [hSB [hSV [hQV [hNo hPatch]]]]]]]] :=
  @nu_submanifold_balanced_patch_exists R h2 n j nu hTop
    G B V b hNu hGI hB hb hV hbV hSup hBG0.
exists S, Q, p, eta; split; first exact hSB.
split.
- move=> x hx; exact: @hWU x (@hSV x hx).1.
split; last exact hPatch.
move=> x hxQ; have [hxW _] := @hQV x hxQ.
split; first exact: @hWU x hxW.
exists P, hPI; split; last exact: @hNo x hxQ.
by move=> hAtX; exact ((@hNear x hAtX).2 hxW).
Qed.
End NuSubmanifoldOpenPatch.
