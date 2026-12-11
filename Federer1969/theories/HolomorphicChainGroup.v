(** Federer (1969), 4.2.29, p. 434. Locally rectifiable
    holomorphic chains of W in U form an additive group
    with the original support and boundary conditions. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed
  FiniteCoordinates GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm NormDifferentialUP HilbertFormCompactness
  HolomorphicCoordinateNorm ComplexNormUP ComplexPairCoordinates
  StandardHermitianCoordinates
  ComplexEuclideanCoordinates ComplexEuclideanCoordinateTopology
  HolomorphicSetLocalDepth TopologicalGroupUP
  AlternatingForms CurrentSpaces CurrentBoundary CurrentSupportNegate
  CurrentSupportExtensionality CurrentSupportLinearUnion
  IntegralCurrentClassesUP IntegralCurrentLocalClasses
  FunctionalSupportRelativeClosed HolomorphicChainUP
  HolomorphicChainSupportDepth.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicChainGroup.
Variable R : realType.
Variables n m : nat.
Hypothesis h2 : (1 + 1 : R) != 0.
Local Notation CX := (coordinate_space (ComplexScalars.C R) n).
Local Notation X := (R_n R (n+n)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n+n))).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R
  (n+n))).
Local Notation hNC := (complex_norm_real (@holomorphic_coordinate_norm_laws R
  n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation CT := (real_norm_metric_space hNC).
Local Notation pair := (@complex_real_coordinate_hom R n).
Local Notation realU := (@holomorphic_chain_real_domain R n).
Variable W : set CX.
Hypothesis hW : forall x, realU W x -> norm_domain_interior NX (realU W) x.
Variable U : set CX.
Local Notation RW := (realU W).
Local Notation Cur d := (@current_space R h2 (n+n) RW hW d).
Local Notation spt d := (@current_support R h2 (n+n) RW hW d).
Local Notation cspt d := (@holomorphic_chain_complex_support R n h2 W hW d).
Local Notation BdFree d := (@holomorphic_chain_boundary_free R n h2 W hW U d).
Local Notation Chain := (@is_holomorphic_chain R n h2 W hW U m).
Local Notation Rect :=
  (@is_locally_rectifiable_current R h2 (n+n) RW hW (m+m)).
Local Notation dimS := (@holomorphic_set_local_depth R n).

(** Source for [holomorphic_chain_boundary_free_subgroup]:
    vanishing of the boundary on U is preserved under the
    group operations in Federer 4.2.29, p. 434. *)
Lemma holomorphic_chain_boundary_free_subgroup d :
  is_subgroup (fun S T : Cur d => S+T) (fun T => -T) 0 (BdFree d).
Proof.
case: d=> [|j]; first by constructor.
constructor.
- move=> x hx.
  have h0 := (@current_empty_support_iff_zero R h2 (n+n) j RW hW
    (0 : Cur j)).2 (erefl 0).
  by rewrite linear0; exact: h0 x.
- move=> S T hS hT x hx.
  rewrite linearD=> h.
  have hLin := @current_support_linear_union R h2 (n+n) j RW hW 1
    (@current_boundary R h2 (n+n) j RW hW S)
    (@current_boundary R h2 (n+n) j RW hW T) x.
  rewrite scale1r in hLin.
  by case: (hLin h); [apply: hS x hx | apply: hT x hx].
move=> S hS x hx; by rewrite linearN current_support_negate; exact: hS x hx.
Qed.

(** Source for [holomorphic_chain_support_relative_closed]:
    the support appearing in Federer 4.2.29, p. 434 is
    closed relative to the original complex ambient W. *)
Lemma holomorphic_chain_support_relative_closed d (T : Cur d) :
  exists F : set CX, @closed CT F /\ cspt d T = W `&` F.
Proof.
have [F [hF eF]] := @functional_support_relative_closed R X (A_m X R^o d)
  NX hNX RW (@current_test_space R h2 (n+n) RW hW d)
  (@current_test_value R h2 (n+n) RW hW d) (@current_value R h2 (n+n) RW hW d
  T).
pose Fc := [set x : CX | F (pair x)].
exists Fc; split.
- exact: ((@continuous_closedP CT XT (fun x => pair x)).1
    (@complex_real_coordinate_hom_continuous R n) F hF).
have eSupp : spt d T = RW `&` F := eF.
apply: funext=> x; rewrite /holomorphic_chain_complex_support eSupp.
change ((W (@complex_from_real_coordinates R n
    (@complex_real_coordinates R n x)) /\ F (pair x)) =
  (W x /\ F (pair x))).
by rewrite complex_real_coordinatesK.
Qed.

(** Source for [holomorphic_chain_missing_support_union]:
    at an ambient point outside one of the supports,
    the hull of their union agrees locally with the
    other hull, as needed in Federer 4.2.29, p. 434. *)
Lemma holomorphic_chain_missing_support_union d (T : Cur d)
    (S : set CX) a :
  W a -> ~ cspt d T a -> dimS (S `|` cspt d T) a = dimS S a.
Proof.
move=> ha hNo.
have [F [hF eF]] := holomorphic_chain_support_relative_closed T.
have hFa : ~ F a by move=> hx; apply: hNo; rewrite eF; split.
apply: (@holomorphic_chain_local_depth_agreement R n
  (S `|` cspt d T) S (~` F) a (closed_openC hF) hFa).
move=> x hx; split; last by move=> hs; left.
move=> [hs | ht]; first exact hs.
rewrite eF in ht; exact: False_ind _ (hx ht.2).
Qed.

(** Source for [federer_4_2_29_holomorphic_chain_subgroup]:
    Federer 4.2.29, p. 434, sums and differences of
    holomorphic chains of W in U stay in that class. *)
Theorem federer_4_2_29_holomorphic_chain_subgroup :
  @open CT U -> U `<=` W ->
  is_subgroup (fun S T : Cur (m+m) => S+T) (fun T => -T) 0 Chain.
Proof.
move=> hOpenU hUW.
have hRect := @locally_rectifiable_current_subgroup R h2 (n+n) (m+m) RW hW.
have hBd := holomorphic_chain_boundary_free_subgroup (m+m).
constructor.
- split=> //; split=> //; split; first exact: subgroup_unit hRect.
  split; first exact: subgroup_unit hBd.
  move=> a _ ha; exfalso.
  exact: ((@current_empty_support_iff_zero R h2 (n+n) (m+m) RW hW
    (0 : Cur (m+m))).2 (erefl 0) (pair a) ha).
- move=> S T [_ [_ [hRS [hBS hDS]]]] [_ [_ [hRT [hBT hDT]]]].
  split=> //; split=> //.
  split.
  + exact: (@subgroup_mul (Cur (m+m)) _ _ _ Rect hRect S T hRS hRT).
  split.
  + exact: (@subgroup_mul (Cur (m+m)) _ _ _ (BdFree (m+m)) hBd S T hBS hBT).
  move=> a haU ha.
  have hSub : cspt (m+m) (S+T) `<=` cspt (m+m) S `|` cspt (m+m) T.
    move=> x hx.
    have h := @current_support_linear_union R h2 (n+n) (m+m) RW hW
      1 S T (pair x).
    by rewrite scale1r in h; exact: h hx.
  apply: leq_trans (@holomorphic_chain_local_depth_mono R n _ _ a hSub) _.
  case: (pselect (cspt (m+m) S a))=> haS;
    case: (pselect (cspt (m+m) T a))=> haT.
  + apply: leq_trans (@holomorphic_chain_local_depth_union R n _ _ a) _.
    by rewrite geq_max (hDS a haU haS) (hDT a haU haT).
  + rewrite (@holomorphic_chain_missing_support_union (m+m) T _
      a (@hUW a haU) haT).
    exact: hDS a haU haS.
  + rewrite setUC (@holomorphic_chain_missing_support_union (m+m) S _
      a (@hUW a haU) haS).
    exact: hDT a haU haT.
  exfalso; have [hx | hx] := @hSub a ha; [exact: haS hx | exact: haT hx].
move=> S [_ [_ [hRS [hBS hDS]]]].
split=> //; split=> //.
split.
- exact: (@subgroup_inv (Cur (m+m)) _ _ _ Rect hRect S hRS).
split.
- exact: (@subgroup_inv (Cur (m+m)) _ _ _ (BdFree (m+m)) hBd S hBS).
have e : cspt (m+m) (-S) = cspt (m+m) S.
  by rewrite /holomorphic_chain_complex_support current_support_negate.
by rewrite e.
Qed.
End HolomorphicChainGroup.
