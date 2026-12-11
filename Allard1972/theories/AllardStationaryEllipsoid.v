(** Allard (1972), proof of 5.3, p. 450. The possible
    centres for the bundle point (x,S) form the open
    convex ellipsoid |x-a|+|a|<r. It contains the
    origin for each x in the source ball. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerNormInequalities InnerNormedTopology InnerConvex NormMetricScaleContinuity
  Hom HomInner HomSpaceTopology FiniteCoordinates TensorUP MetricSubsetBackground
  TopologicalProductMaps CoveringFamilyUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardImageVarifoldMaps.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StationaryEllipsoid.
Variables (R : realType) (n k : nat) (r : R).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation H := (Hom E E).
Local Notation Y := (inner_metric_space (hom_inner_productP IP IP (@coordinate_basisP R n))).
Local Notation GB := (grassmann_bundle R n k).

Definition allard_5_3_ellipsoid (x : X) : set X := [set a : X | N (x-a)+N a < r].

Definition allard_5_3_affine_plane (z : GB) : set X :=
  [set a : X | (set_val z.2 : H) (z.1-a) = z.1-a].

Lemma allard_5_3_ellipsoid_centre x :
  metric_open_ball (0:X) r x -> allard_5_3_ellipsoid x 0.
Proof.
by change (mdist (0:X) x < r -> N (x-0)+N 0 < r);
  rewrite inner_metric_distanceE sub0r inner_normN subr0 inner_norm0 addr0.
Qed.

Lemma allard_5_3_ellipsoid_inside x :
  allard_5_3_ellipsoid x `<=` metric_open_ball (0:X) r.
Proof.
move=> a inside; change (is_true (N (x-a)+N a < r)) in inside.
change (is_true (mdist (0:X) a < r)); rewrite inner_metric_distanceE sub0r inner_normN.
apply: le_lt_trans _ inside.
by rewrite -[N a in leLHS]add0r lerD2r inner_norm_nonnegative.
Qed.

Lemma allard_5_3_ellipsoid_convex x : @is_inner_convex R E (allard_5_3_ellipsoid x).
Proof.
move=> a b ha hb t t0 t1.
have s0 : 0 <= 1-t by rewrite subr_ge0.
have split_x : x-((1-t)*:a+t*:b) = (1-t)*:(x-a)+t*:(x-b).
  by rewrite !scalerBr addrACA -scalerDl subrK scale1r opprD addrA.
have convex_norm u v : N ((1-t)*:u+t*:v) <= (1-t)*N u+t*N v.
  have compare := inner_norm_triangle IP ((1-t)*:u) (t*:v).
  by rewrite !inner_normZ (ger0_norm s0) (ger0_norm t0) in compare.
have bound := lerD (convex_norm (x-a) (x-b)) (convex_norm a b).
rewrite -split_x in bound.
apply: le_lt_trans bound _.
change (is_true (N (x-a)+N a < r)) in ha.
change (is_true (N (x-b)+N b < r)) in hb.
have weighted : (1-t)*N (x-a)+t*N (x-b)+((1-t)*N a+t*N b) =
    (1-t)*(N (x-a)+N a)+t*(N (x-b)+N b) by ring.
rewrite weighted.
case: (eqVneq t 0)=> [->|t_ne].
- by rewrite subr0 mul1r mul0r addr0.
- have t_pos : 0 < t by rewrite lt_neqAle eq_sym t_ne t0.
  have lt_part : t*(N (x-b)+N b) < t*r by rewrite ltr_pM2l.
  have le_part := ler_wpM2l s0 (ltW ha).
  have step := ler_ltD le_part lt_part.
  by rewrite -mulrDl subrK mul1r in step.
Qed.

Local Lemma allard_5_3_radial_pair_continuous :
  continuous (fun p : GB * X => (p.1.1-p.2 : X)).
Proof.
move=> p; apply: (@cvgB R [the pseudoMetricNormedZmodType R of X]).
- exact: (continuous_comp (@first_projection_continuous GB X p)
    (@grassmann_bundle_point_continuous R n k p.1)).
- exact: (@second_projection_continuous GB X p).
Qed.

Lemma allard_5_3_ellipsoid_pair_open :
  open [set p : GB * X | allard_5_3_ellipsoid p.1.1 p.2].
Proof.
apply: (@open_comp (GB*X)%type R^o (fun p => N (p.1.1-p.2)+N p.2) [set y : R^o | y < r]);
  last exact: open_lt.
move=> p _; apply: (@continuousD R R^o (GB*X)%type).
- exact: (continuous_comp (@allard_5_3_radial_pair_continuous p)
    (@norm_continuous R X (p.1.1-p.2))).
- exact: (continuous_comp (@second_projection_continuous GB X p)
    (@norm_continuous R X p.2)).
Qed.

Lemma allard_5_3_ellipsoid_open x : open (allard_5_3_ellipsoid x).
Proof.
apply: (@open_comp X R^o (fun a => N (x-a)+N a) [set y : R^o | y < r]); last exact: open_lt.
move=> a _.
have difference : (fun b : X => (x-b : X)) @ nbhs a --> (x-a : X).
  by apply: (@cvgB R [the pseudoMetricNormedZmodType R of X]); [exact: cvg_cst | exact: cvg_id].
have first_norm : (fun b : X => N (x-b)) @ nbhs a --> N (x-a).
  exact: (continuous_comp difference (@norm_continuous R X (x-a))).
have second_norm : (fun b : X => N b) @ nbhs a --> N a := @norm_continuous R X a.
exact: (cvgD first_norm second_norm).
Qed.

Lemma allard_5_3_affine_pair_closed :
  closed [set p : GB * X | allard_5_3_affine_plane p.1 p.2].
Proof.
apply: (@closed_equalizer (GB*X)%type X
  (fun p => ((set_val p.1.2 : H) (p.1.1-p.2) : X))
  (fun p => (p.1.1-p.2 : X)) (@metric_hausdorff R X) _ allard_5_3_radial_pair_continuous).
have plane_inclusion : continuous (fun z : GB => (set_val z.2 : Y)).
  exact: (@continuous_function_composition GB (projection_grassmann R n k) Y
    (fun z : GB => z.2) (set_val : projection_grassmann R n k -> Y)
    (@grassmann_bundle_plane_continuous R n k)
    (@metric_subset_inclusion_continuous R Y (orthogonal_projectors R n k))).
have plane : continuous (fun p : GB * X => (set_val p.1.2 : Y)).
  move=> p; exact: (continuous_comp (@first_projection_continuous GB X p) (@plane_inclusion p.1)).
have pair : continuous (fun p : GB * X => ((set_val p.1.2 : Y), (p.1.1-p.2 : X))).
  apply: topological_pair_continuous; [exact: plane | exact: allard_5_3_radial_pair_continuous].
move=> p; exact: (continuous_comp (pair p)
  (@hom_evaluation_continuous R E E _ _ IP IP n _ (@coordinate_basisP R n)
    ((set_val p.1.2 : Y), (p.1.1-p.2 : X)))).
Qed.

Lemma allard_5_3_affine_plane_closed (z : GB) : closed (allard_5_3_affine_plane z).
Proof.
apply: (@preimage_closed X (GB*X)%type (fun a=> (z,a)) _ _ allard_5_3_affine_pair_closed).
have cst : forall x : X, @continuous_at X GB x (fun _ => z).
  by move=> a; exact: (@cvg_cst GB z X (nbhs a) (nbhs_filter a)).
have identity : forall x : X, @continuous_at X X x id by move=> a.
have pair := @topological_pair_continuous X GB X (fun _=>z) id cst identity.
by move=> a _; exact: pair.
Qed.

Lemma allard_5_3_affine_plane_through_origin (z : GB) :
  allard_5_3_affine_plane z 0 ->
  allard_5_3_affine_plane z = [set a : X | (set_val z.2 : H) a = a].
Proof.
move=> at_origin.
change ((set_val z.2 : H) (z.1-0) = z.1-0) in at_origin.
rewrite subr0 in at_origin.
apply/seteqP; split=> a.
- move=> fixed_difference.
  change ((set_val z.2 : H) (z.1-a) = z.1-a) in fixed_difference.
  rewrite linearB in fixed_difference.
  change ((set_val z.2 : H) z.1 - (set_val z.2 : H) a = z.1-a) in fixed_difference.
  rewrite at_origin in fixed_difference.
  change ((set_val z.2 : H) a = a).
  have cancelling := congr1 (fun v : E => z.1 - v) fixed_difference.
  by rewrite !subKr in cancelling.
- change ((set_val z.2 : H) a = a -> (set_val z.2 : H) (z.1-a) = z.1-a).
  move=> fixed_a; rewrite linearB.
  change ((set_val z.2 : H) z.1 - (set_val z.2 : H) a = z.1-a).
  by rewrite at_origin fixed_a.
Qed.

End StationaryEllipsoid.
