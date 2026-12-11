(** Federer (1969), 4.3.17(1), p. 457. The complete chart
    model and its finite oriented open patch have the same
    local flat limits at all points of the patch. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology functions.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  InnerMetric HilbertFormCompactness TangentConeUP TangentConeLocal
  NormBoundedLinearTopology
  CurrentSpaces CurrentSupportGeometry CurrentSupportNegate
  CurrentCoefficientNorms CurrentDensityAction
  EuclideanSubmanifoldUP SubmanifoldOrientationUP
  SubmanifoldOrientationCurrentUP
  HausdorffMeasure MeasureRestriction CurrentTangentLocalFlat
  CurrentTangentRescaling CurrentTangentGermLimit CurrentTangentResidualLimit
  CurrentTangentOrientedPatch.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentOrientedPatchLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation V :=
  (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Local Notation H := (@hausdorff_measure R IT m).
Local Notation Rscale x r hr T := (@current_tangent_rescale R h2 n m x r hr T).
Local Notation Limit := (@is_current_local_flat_limit_at_infinity R h2 n m).
Variables (B W : set XT) (T Q : C).
Local Notation A := (B `&` W).
Local Notation BT := [the topologicalType of set_type (B : set XT)].
Local Notation AT := [the topologicalType of set_type (A : set XT)].
Variables (zeta : BT -> V) (eta : AT -> V).
Hypotheses (hB : @is_euclidean_submanifold R n m 1 B)
  (hA : @is_euclidean_submanifold R n m 1 A).
Hypotheses (hZ : @is_submanifold_orienting_field R h2 n m B zeta)
  (hE : @is_submanifold_orienting_field R h2 n m A eta).
Hypotheses (hT : @is_submanifold_orientation_current R h2 n m Full hFull B
  zeta T)
  (hQ : @is_submanifold_orientation_current R h2 n m Full hFull A eta Q).
Hypothesis hW : open W.
Hypothesis hSame : forall (b : BT) (a : AT), set_val b = set_val a -> zeta b =
  eta a.

(** Source for [current_tangent_oriented_patch_limit]:
    The orientation and tangent limit on an open manifold patch agree with
    the whole chart near each point in 4.3.17(1), p. 457. *)
Theorem current_tangent_oriented_patch_limit :
  (forall b : BT, exists P : C,
    @is_current_density_action R h2 n m
      (measure_restrict H (norm_tangent_cone NX B (set_val b)))
      (fun _ => zeta b) P /\
    Limit (fun r hr => Rscale (set_val b) r hr T) P) ->
  forall a : AT, exists P : C,
    @is_current_density_action R h2 n m
      (measure_restrict H (norm_tangent_cone NX A (set_val a)))
      (fun _ => eta a) P /\
    Limit (fun r hr => Rscale (set_val a) r hr Q) P.
Proof.
move=> hFullModels a.
have [hAb hAw] := set_valP a.
pose b := (exist _ (set_val a) (mem_set hAb) : BT).
have [P [hAct hL]] := hFullModels b.
have hGerm := @current_tangent_oriented_patch_germ R h2 n m B W T Q
  zeta eta hB hA hZ hE hT hQ hW hSame.
pose x := set_val a.
have hOff : ~ spt (Q-T) x.
  rewrite -opprB current_support_negate=> hS.
  exact: (hGerm x hS hAw).
exists P; split.
- have hInt : norm_domain_interior NX W x :=
    (@norm_domain_interior_neighbourhood R X NX hNX W x).2
      (open_nbhs_nbhs (conj hW hAw)).
  rewrite (@norm_tangent_open_restriction R X NX B W x hInt).
  by rewrite -(@hSame b a erefl).
apply: (@current_tangent_add_vanishing_error R h2 n m Q T P x) _ hL.
apply: (@current_tangent_rescale_germ_limit R h2 n m (Q-T) 0 0 x).
- by rewrite subr0.
exact: (@current_tangent_rescale_zero R h2 n m x).
Qed.
End CurrentTangentOrientedPatchLimit.
