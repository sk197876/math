(** Federer (1969), 4.1.24, p. 381, and 4.2.26, pp. 425, 432.
    Compare a local integral flat germ in an open domain with
    an actual full-space balanced lift. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import IntegralCurrentUnionInclusions
  GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  CurrentSpaces CurrentSupportLinearUnion CurrentSupportNegate FlatCurrentsUP
  IntegralCurrentClassesUP IntegralCurrentInclusions
  FlatChainLocalisationTransfer FlatChainsModNuCongruence
  FlatChainsModNuSplit FlatChainsModNuPushforward FlatChainsModNuSliceLimit
  CurrentFlatLipschitzPushforwardSealed NuSubmanifoldLocalSupport
  NuSubmanifoldOpenPush NuSubmanifoldOpenInclusion NuSubmanifoldModularGerms.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldLocalLift.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation F := (@setT X).
Local Notation hF := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation C V hV := (@current_space R h2 n V hV m).
Local Notation GIF V hV := (@is_integral_flat_current R h2 n V hV m).
Local Notation spt V hV := (@current_support R h2 n V hV m).
Local Notation sptNu V hV := (@nu_support R h2 n V hV nu m).
Local Notation Id := (fun (x : X) => x).
Local Notation hId := (fun (x : X) (_ : U x) => (Logic.I : True)).
Local Notation lId := (@flat_chain_localisation_identity_lipschitz R n U hU).
Local Notation Inc := (@CurrentFlatLipschitzPushforward.value R h2 n n m
  U F hU hF Id hId lId).

(** Source for [nu_submanifold_local_lift]:
    The local comparison of p. 432 is checked using an ordinary
    integral flat germ of 4.1.24 in the original open domain. *)
Definition nu_submanifold_local_lift (T : C U hU) (S : C F hF) (x : X) : Prop :=
  U x /\ exists (P : C U hU) (hP : GIF U hU P),
    ~ spt U hU (T - P) x /\
    ~ sptNu F hF (Inc P (integral_flat_current_is_flat hP) - S) x.

(** Source for [nu_submanifold_local_lift_support]:
    The comparison with a lift preserves exactly the modular support
    membership at a point of the original open set, pp. 425, 432. *)
Lemma nu_submanifold_local_lift_support (T : C U hU) (S : C F hF) (x : X) :
  nu_submanifold_local_lift T S x ->
  (@nu_local_integral_flat_support R h2 n nu U hU m T x <-> sptNu F hF S x).
Proof.
move=> [hx [P [hPI [hN hA]]]].
pose hPF := integral_flat_current_is_flat hPI.
have h1 := @nu_local_integral_flat_support_germ R h2 n nu U hU m
  T P x hx hPI hN.
have h2' := @nu_submanifold_open_inclusion_modular_support R h2 n nu m
  U hU P hPF x hPI hx.
have h3 := @nu_submanifold_modular_avoid_agreement R h2 n nu F hF m
  (Inc P hPF) S x hA.
split.
- by move=> h; exact: h3.1 (h2'.2 (h1.1 h)).
by move=> h; exact: h1.2 (h2'.1 (h3.2 h)).
Qed.

(** Source for [nu_submanifold_local_lift_overlap]:
    Two local lifts of a germ in U have equal modular germs in
    the full space. The open-domain inclusion is applied to
    the difference of the two ordinary witnesses. *)
Lemma nu_submanifold_local_lift_overlap (T : C U hU) (S1 S2 : C F hF)
    (x : X) :
  nu_submanifold_local_lift T S1 x -> nu_submanifold_local_lift T S2 x ->
  ~ sptNu F hF (S1 - S2) x.
Proof.
move=> [hx [P1 [hP1 [hA1 hM1]]]] [_ [P2 [hP2 [hA2 hM2]]]].
have e : P1 - P2 = (-1) *: (T - P1) + (T - P2)
  by rewrite scaleN1r opprB addrA subrK.
have hD : ~ spt U hU (P1 - P2) x.
  move=> hAt; rewrite e in hAt.
  have hUnion := @current_support_linear_union R h2 n m U hU (-1)
    (T - P1) (T - P2).
  by case: (hUnion x hAt)=> [hA|hA]; [exact: hA1 hA|exact: hA2 hA].
have hDI := nu_gif_sub hP1 hP2.
pose hF1 := integral_flat_current_is_flat hP1.
pose hF2 := integral_flat_current_is_flat hP2.
pose hDF := integral_flat_current_is_flat hDI.
have hM : ~ sptNu U hU (P1 - P2) x := fun hAt => hD
  (@federer_4_2_26_support_subset R h2 n U hU nu m (P1 - P2) hDI x hAt).
have hInc := @nu_submanifold_open_inclusion_modular_support R h2 n nu m
  U hU (P1 - P2) hDF x hDI hx.
have hM' : ~ sptNu F hF (Inc P1 hF1 - Inc P2 hF2) x.
  rewrite -(@nu_flat_push_sub R h2 n n U F hU hF Id hId lId
    m P1 P2 hF1 hF2 hDF).
  exact: (fun h => hM (hInc.1 h)).
have hMS := nu_submanifold_modular_avoid_sub hM1 hM'.
have e1 : (Inc P1 hF1 - S1) - (Inc P1 hF1 - Inc P2 hF2) = Inc P2 hF2 - S1
  by rewrite nu_zmod_swap_sub subrr add0r opprB.
rewrite e1 in hMS.
have hS := nu_submanifold_modular_avoid_sub hM2 hMS.
have e2 : (Inc P2 hF2 - S2) - (Inc P2 hF2 - S1) = S1 - S2
  by rewrite nu_zmod_swap_sub subrr add0r opprB.
by rewrite e2 in hS.
Qed.
End NuSubmanifoldLocalLift.
