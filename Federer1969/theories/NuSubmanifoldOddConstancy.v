(** Federer (1969), 4.2.26, p. 432. The extension to odd modulus
    of the connected-component constancy in 4.1.31(2), pp. 389–390,
    on its original open domain with the local current germ. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  CurrentSpaces CurrentCoefficientNorms CurrentBoundary IntegralCurrentClassesUP
  IntegralCurrentLocalClasses FlatChainsModNuCongruence
  EuclideanSubmanifoldUP SubmanifoldOrientationUP
  SubmanifoldOrientationConnected
  SubmanifoldOrientationOpenRestriction SubmanifoldOrientationActionScale
  SubmanifoldConstancyPatchUP SubmanifoldConstancyPatchInteger
  SubmanifoldComponentConstancyUP SubmanifoldComponentPatchTopology
  NuRepresentativeDefinition NuRepresentativeOdd NuSubmanifoldTopBoundary
  NuSubmanifoldLocalSupport NuSubmanifoldLocalLift NuSubmanifoldComponentPatches
  NuSubmanifoldComponentGluing NuSubmanifoldComponentGerm NuSubmanifoldOddLocal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldOddConstancy.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j k : nat.
Local Notation m := j.+1.
Local Notation nu := k.*2.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation F := (@setT X).
Local Notation hF := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation VT :=
  (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable T : @current_space R h2 n U hU m.
Variable B : set XT.
Hypothesis hBU : B `<=` U.
Hypothesis hB : @is_euclidean_submanifold R n m 1%N B.
Variable b : X.
Local Notation D := (@connected_component XT B b).
Local Notation DT := [the topologicalType of set_type (D : set XT)].
Local Notation Support p := (@nu_local_integral_flat_support R h2 n nu U hU p).
Local Notation Germ :=
  (@is_nu_submanifold_oriented_current_germ R h2 n j nu U hU T B b).
Local Notation I := (@nu_submanifold_component_patch R h2 n j nu U hU T B b).
Local Notation Lift := (@nu_component_patch_lift R h2 n j nu U hU T B b).
Local Notation triple := (@nu_component_patch_triple R h2 n j nu U hU T B b).
Local Notation coeff i := (@component_patch_coefficient R h2 n j F hF
  B D (Lift i) (triple i)).
Local Notation P i := (@component_patch_on_component R h2 n j F hF B b
  (Lift i) (triple i)).
Local Notation laws i := (@component_patch_laws R h2 n j F hF B D
  (Lift i) (triple i)).
Hypothesis hLocal : @is_locally_integral_flat_current R h2 n U hU m T.
Hypothesis hExt : @closed (subspace U) (Support m T `\` B).
Hypothesis hBoundary : Support j (@current_boundary R h2 n j U hU T)
  `<=` U `\` B.
Hypothesis hMeet : exists x, D x /\ Support m T x.

(** Source for [federer_4_2_26_odd_component_positive_constancy]:
    The odd-modulus extension of 4.1.31(2) on p. 432, with
    the positive integer multiplicity from the supplement in 4.2.27. *)
Theorem federer_4_2_26_odd_component_positive_constancy :
  exists q : nat, exists zeta : DT -> VT,
    (0 < q)%N /\ @is_submanifold_orienting_field R h2 n m D zeta /\
    (D `<=` Support m T) /\ Germ zeta q%:R.
Proof.
have hNu : (0 < nu)%N := ltn0Sn _.
have hTop S x hS hNo := @nu_submanifold_top_boundary_avoidance R h2 j nu
  (@federer_4_2_26_odd_representatives_unique R h2 m m k)
    S x hNu hS hNo.
have hCover := @nu_submanifold_component_patch_cover R h2 n j nu U hU T B b
  hTop hNu hBU hB hLocal hExt hBoundary.
have [r [zeta [hr [hZ [hLabels hField]]]]] :=
  @nu_submanifold_component_field_gluing R h2 n j nu U hU T B b hB
    hCover hMeet (@federer_4_2_26_odd_representatives_unique R h2 n m k) hNu.
have hGerm := @nu_submanifold_component_patches_give_germ R h2 n j nu
  U hU T B b hB hCover r zeta hLabels hField.
have hSupport : D `<=` Support m T.
  move=> x hx; pose c : DT := exist _ x (mem_set hx).
  have [i hc] := hCover c.
  have hPos : 0 < coeff i by rewrite hLabels.
  have hX := (@nu_submanifold_component_patch_positive_support R h2 n j nu
    U hU T B b hB i c hc).1 hPos.
  have hSNu := @nu_submanifold_own_balanced_support R h2 n nu m hF
    (Lift i) hNu (nu_component_patch_balanced i) x hX.
  apply: (@nu_submanifold_local_lift_support R h2 n nu m U hU T (Lift i) x
    (@nu_component_patch_agreement R h2 n j nu U hU T B b i x hc)).2.
  exact hSNu.
have [a [ha _]] := hMeet.
pose c : DT := exist _ a (mem_set ha).
have [i hi] := hCover c.
have hRect := global_rectifiable_current_is_local
  (nu_component_patch_balanced i).1.
have hP : 0 < coeff i by rewrite hLabels.
have [q [hq eQ]] := @submanifold_constancy_patch_positive_integer R h2 n j
  F hF B (subsetT _) hB (Lift i) hRect _ _ _ _ (laws i) hP.
have e : r = q%:R := eq_trans (esym (hLabels i)) eQ.
exists q, zeta; split; first exact hq.
split; first exact hZ.
split; first exact hSupport.
by rewrite -e.
Qed.

(** Source for [nu_submanifold_oriented_germ_opposite]:
    Reversing the orientation preserves the modular germ and reverses
    the sign of its coefficient, as in 4.1.31(2), p. 389. *)
Local Lemma nu_submanifold_oriented_germ_opposite (zeta : DT -> VT) (r : R) :
  Germ zeta r -> Germ (fun c => - zeta c) (-r).
Proof.
move=> hG c.
have [O [hO [hOU [hOpen [hPoint [A [P0 [hAR [hA [hP hEq]]]]]]]]]] := hG c.
pose ori := @submanifold_orientation_restriction R h2 n m D O zeta.
pose opp := @submanifold_orientation_restriction R h2 n m D O
  (fun d => - zeta d).
have hAction := @submanifold_orientation_current_action_scale R h2 n m O hO
  (D `&` O) ori P0 (-1) hP.
have hFields : (fun d => (-1 : R) *: ori d) = opp.
  apply: funext=> d.
  by rewrite /ori /opp /submanifold_orientation_restriction scaleN1r.
rewrite hFields scaleN1r in hAction.
exists O, hO, hOU; split; first exact hOpen.
split; first exact hPoint.
exists A, (-P0); split; first exact hAR.
split; first exact hA.
split; first exact hAction.
by rewrite scalerN scaleNr opprK.
Qed.

(** Source for [federer_4_2_26_odd_component_constancy]:
    For either orienting field on the actual component, the
    local multiplicity is a nonzero signed integer. *)
Theorem federer_4_2_26_odd_component_constancy (zeta : DT -> VT) :
  @is_submanifold_orienting_field R h2 n m D zeta ->
  exists q : int, q != 0 /\ Germ zeta q%:~R.
Proof.
move=> hZeta.
have [q [theta [hQ [hTheta [hSupport hG]]]]] :=
  federer_4_2_26_odd_component_positive_constancy.
have hQN : (Posz q) != 0.
  apply/eqP=> hZero.
  have hCast := congr1 (fun z : int => (z%:~R : R)) hZero.
  change ((q%:R : R) = 0) in hCast.
  have hPos : (0 : R) < q%:R by rewrite ltr0n.
  by move: hPos; rewrite hCast ltxx.
have [hSame|hOpp] := @submanifold_orientations_at_most_two R h2 n m D
  theta zeta hTheta hZeta (@component_connected XT B b).
- exists (Posz q); split; first exact hQN.
  by rewrite hSame.
exists (-Posz q)%Z; split; first by rewrite oppr_eq0.
rewrite mulrNz hOpp.
exact: nu_submanifold_oriented_germ_opposite hG.
Qed.
End NuSubmanifoldOddConstancy.
