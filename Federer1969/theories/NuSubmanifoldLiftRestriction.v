(** Federer (1969), 4.1.29, p. 386, and 4.2.26, pp. 425, 432.
    A local balanced lift supported in U restricts to an actual
    rectifiable current in U with the original modular germ. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import Hom Bilinear GrassmannAbbreviations
  EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  FiniteCoordinates HilbertFormCompactness SmoothCompactSet
  SmoothCompactNeighbourhoods CurrentSpaces CurrentSupportLinearUnion
  CurrentSupportExtensionality CurrentSupportNegate CurrentOpenRestriction
  CurrentOpenRestrictionSupport FlatCurrentsUP IntegralCurrentClassesUP
  IntegralCurrentInclusions IntegralCurrentUnionInclusions
  RectifiableCurrentOpenNeighbourhood AdmissibleDeformationRectifiableIndex
  AdmissibleDeformationRectifiableRestriction CurrentLipschitzCompactImage
  FlatChainLocalisationTransfer FlatChainsModNuCongruence FlatChainsModNuSplit
  FlatChainsModNuSliceLimit
  FlatChainsModNuPushforward CurrentFlatLipschitzPushforwardSealed
  NuSubmanifoldOpenInclusion NuSubmanifoldLocalSupport NuSubmanifoldLocalLift.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldLiftRestriction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation F := (@setT X).
Local Notation hF := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation C V hV := (@current_space R h2 n V hV m).
Local Notation Rect V hV := (@is_rectifiable_current R h2 n V hV m).
Local Notation GIF V hV := (@is_integral_flat_current R h2 n V hV m).
Local Notation spt V hV := (@current_support R h2 n V hV m).
Local Notation sptNu V hV := (@nu_support R h2 n V hV nu m).
Local Notation Id := (fun (x : X) => x).
Local Notation hId := (fun (x : X) (_ : U x) => (Logic.I : True)).
Local Notation lId := (@flat_chain_localisation_identity_lipschitz R n U hU).
Local Notation Inc := (@CurrentFlatLipschitzPushforward.value R h2 n n m
  U F hU hF Id hId lId).
Local Notation Restrict := (@current_open_restriction R h2 n m U F hU hF hId).

(** Source for [nu_submanifold_restrict_rectifiable_lift]:
    The compact supported rectifiable lift can be viewed in its
    original open neighbourhood, by Federer 4.1.29, p. 386. *)
Lemma nu_submanifold_restrict_rectifiable_lift (S : C F hF) :
  Rect F hF S -> spt F hF S `<=` U -> Rect U hU (Restrict S).
Proof.
move=> hSR hSU.
pose J := @Build_smooth_compact_set R X NX hNX U (spt F hF S)
  hSU (rectifiable_current_compact_support hSR).
have [K hK] := @smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU J.
pose KF := @Build_smooth_compact_set R X NX hNX F
  (smooth_compact_carrier K) (fun _ _ => Logic.I) (smooth_compact_is_compact K).
have hKF := @rectifiable_current_interior_index R h2 n F hF m KF S hSR hK.
have hKU : smooth_compact_carrier KF `<=` U := smooth_compact_in_domain K.
exists (@current_compact_index_in_open R n F U KF hKU).
exact: (@rectifiable_current_open_neighbourhood R h2 n m F U hF hU hId
  KF hKU S hKF).
Qed.

(** Source for [nu_submanifold_restrict_lift_inclusion]:
    Inclusion recovers the rectifiable lift supported in U.
    Restriction annihilates the difference, whose support lies in U. *)
Lemma nu_submanifold_restrict_lift_inclusion (S : C F hF)
    (hSF : @is_flat_current R h2 n m U hU (Restrict S)) :
  spt F hF S `<=` U -> Inc (Restrict S) hSF = S.
Proof.
move=> hSU; pose P := Inc (Restrict S) hSF.
have hPU : spt F hF P `<=` U.
  move=> x hx.
  have h := @flat_chain_localisation_push_support R h2 n U F hU hF hId
    m (Restrict S) hSF x hx.
  exact h.1.
have eRest : Restrict P = Restrict S :=
  @flat_chain_localisation_push_restriction R h2 n U F
    hU hF hId m (Restrict S) hSF.
have hRest : Restrict (P - S) = 0.
  by rewrite (Bilinear.linB (hom_linear Restrict) P S) eRest subrr.
apply/eqP; rewrite -subr_eq0; apply/eqP.
apply: (@current_empty_support_iff_zero R h2 n m F hF (P - S)).1.
move=> x hx.
have hxU : U x.
  have hB := @current_support_linear_union R h2 n m F hF (-1) S P.
  rewrite scaleN1r addrC in hB.
  by case: (hB x hx)=> hAt; [exact: hSU x hAt|exact: hPU x hAt].
have hAt : spt U hU (Restrict (P - S)) x.
  rewrite (@current_open_restriction_support R h2 n m U F hU hF hId (P - S)).
  by split.
rewrite hRest in hAt.
exact: ((@current_empty_support_iff_zero R h2 n m U hU 0).2 erefl x hAt).
Qed.

(** Source for [nu_submanifold_local_lift_restrict]:
    The ambient comparison gives an intrinsic modular comparison
    in the original U, as required for the local constancy on p. 432. *)
Lemma nu_submanifold_local_lift_restrict (T : C U hU) (S : C F hF) (x : X) :
  Rect F hF S -> spt F hF S `<=` U ->
  @nu_submanifold_local_lift R h2 n nu m U hU T S x ->
  ~ @nu_local_integral_flat_support R h2 n nu U hU m (T - Restrict S) x.
Proof.
move=> hSR hSU [hx [P [hPI [hN hM]]]].
have hRI := rectifiable_current_is_integral_flat
  (nu_submanifold_restrict_rectifiable_lift hSR hSU).
pose hRF := integral_flat_current_is_flat hRI.
pose hPF := integral_flat_current_is_flat hPI.
have hDI := nu_gif_sub hPI hRI.
pose hDF := integral_flat_current_is_flat hDI.
have e : (T - Restrict S) - (P - Restrict S) = T - P
  by rewrite nu_zmod_swap_sub subrr oppr0 addr0.
have hG : ~ spt U hU ((T - Restrict S) - (P - Restrict S)) x by rewrite e.
have hA := (@nu_local_integral_flat_support_germ R h2 n nu U hU m
  (T - Restrict S) (P - Restrict S) x hx hDI hG).1.
move=> hAt; apply: hM.
have hB := (@nu_submanifold_open_inclusion_modular_support R h2 n nu m
  U hU (P - Restrict S) hDF x hDI hx).2 (hA hAt).
rewrite (@nu_flat_push_sub R h2 n n U F hU hF Id hId lId m
  P (Restrict S) hPF hRF hDF) in hB.
rewrite (nu_submanifold_restrict_lift_inclusion hRF hSU) in hB.
exact hB.
Qed.
End NuSubmanifoldLiftRestriction.
