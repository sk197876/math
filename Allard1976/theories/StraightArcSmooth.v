(** Allard and Almgren (1976), 3(2)--(4), p. 90. A
    nondegenerate open straight segment has a smooth chart,
    obtained by translating the affine line and restricting
    the line parameter to the open interval. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals topology normedtype ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerProductUP
  Hom TensorUP Bilinear ModuleQuotient SubspaceCarrier GrassmannSubspaces FiniteCoordinates HilbertFormCompactness EuclideanCoordinateTopology
  NormDifferentialUP NormClassOneUP NormRegularity NormDiffeomorphismUP NormDiffeomorphismRestriction NormTranslationDiffeomorphism
  EuclideanSubmanifoldUP FiniteInnerSmoothSubmanifoldUP EuclideanPartitionOverlapNeighborhood RealMetricBackground HomeomorphismUP.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardGrassmannSubspaces AllardRadialTranslation.
From Allard1976 Require Import TwoBoundaryPointsCarrier StraightArcDefinition.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StraightArcSmooth.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation dot := (@euclidean_inner_product R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation S := (real_line_metric R).
Local Notation G := (projection_grassmann R n 1).
Variable x y : X.
Local Notation v := (y-x).
Local Notation arc := (@allard_almgren_3_open_segment R n x y).

Theorem allard_almgren_3_open_segment_patch_smooth_submanifold (O : set X) :
  open O -> x != y -> @is_euclidean_smooth_submanifold R n 1 (arc `&` O).
Proof.
move=> open_O distinct.
have v0 : v != 0 by rewrite subr_eq0 eq_sym.
have [e [T [_ [fix_v projector]]]] := @allard_almgren_3_1_unit_boundary_direction R n x y distinct.
pose P := (set_val T : Hom E E).
pose Z := orthogonal_projector_image (projection_grassmannP T).
have [j vj] : exists j : 'I_n, v j != 0.
  apply: contrapT=> none; apply: (negP v0); apply/eqP/ffunP=> j.
  have target : v j=0.
    case: (eqVneq (v j) 0)=> // different.
    by exfalso; apply: none; exists j.
  by rewrite target ffunE.
pose parameter (z : X) : S := (z j)/(v j).
have coord_scale (t : R) (z : X) : (t*:z) j=t*z j by rewrite ffunE.
have value t : parameter (t*:v) = t.
  rewrite /parameter coord_scale.
  have -> : t*v j/(v j)=t*(v j*(v j)^-1) by ring.
  by rewrite mulfV // mulr1.
have continuous_parameter : continuous parameter.
  move=> z; exact: (cvgM (@euclidean_coordinate_continuous R n j z) (cvg_cst _)).
pose flatten (z : X) := (z-x : X).
pose lift (z : X) := (z+x : X).
pose strip := [set z : X | 0 < parameter z < 1].
have strip_open : open strip.
  have preimage : strip=parameter @^-1` ([set t : S | 0 < (t:R)] `&` [set t : S | (t:R)<1]).
    by apply/seteqP; split=> z; rewrite /strip /preimage /mkset /=; [move/andP|move=> [z0 z1]; rewrite z0 z1].
  rewrite preimage; apply: (@open_comp X S parameter _ (fun z _ => continuous_parameter z)).
  exact: (openI (@open_gt R 0) (@open_lt R 1)).
have lift_continuous : continuous lift.
  exact: (homeomorphism_inverse_continuous (@allard_point_shift_homeomorphism R n x)).
pose C := strip `&` (lift @^-1` O).
have C_open : open C := openI strip_open ((continuousP lift).1 lift_continuous O open_O).
have C_interior z : C z -> norm_domain_interior N C z := @inner_open_norm_domain R E (@euclidean_inner_product R n) IP C C_open z.
pose T0 := [set z : X | True /\ C (flatten z)].
have diffeo k : is_norm_diffeomorphism hN hN T0 C flatten lift k.
  exact: (@norm_diffeomorphism_target_restriction R E E N N hN hN setT setT C flatten lift k
    (@norm_translation_diffeomorphism R E N hN x k) (fun _ _ => I) C_interior).
have straightened : flatten @` ((arc `&` O) `&` T0) = [set z : E | grassmann_val Z z /\ C z].
  apply/seteqP; split=> z.
  - move=> [a [[[t t_range <-] _] [_ in_C]] <-]; split; last exact in_C.
    have equal : flatten (x+t*:v)=t*:v by rewrite /flatten (addrC x (t*:v)) addrK.
    rewrite equal.
    apply/(orthogonal_projector_imageE (projection_grassmannP T) _).
    by exists (t*:v); rewrite (linZ (hom_linear P)) fix_v.
  move=> [z_plane Cz].
  have [u projected] := (orthogonal_projector_imageE (projection_grassmannP T) z).1 z_plane.
  have fix_z : P z=z.
    by rewrite -projected (orthogonal_projector_idempotent (projection_grassmannP T)).
  have scalar_v : dot v e != 0.
    by apply/eqP=> zero; move: v0; rewrite -fix_v /P projector zero scale0r eqxx.
  have scale : z=(parameter z)*:v.
    have line : z=dot z e *: e by rewrite -{1}fix_z /P projector.
    have line_v : v=dot v e *: e by rewrite -{1}fix_v /P projector.
    have coeff : parameter z=dot z e/dot v e.
      rewrite /parameter {1}line {1}line_v !coord_scale invfM.
      have ej : e j != 0 by apply/eqP=> zero; move: vj; rewrite {1}line_v coord_scale zero mulr0 eqxx.
      have v_neq : dot v e != 0 := scalar_v.
      field; by rewrite ?mulf_eq0 ?(negPf ej) ?(negPf v_neq).
    by rewrite coeff {2}line_v scalerA divfK // -line.
  exists (lift z); last by rewrite /flatten /lift addrK.
  split.
  + split; last exact Cz.2.
    exists (parameter z); first exact Cz.1.
    by rewrite -scale /lift addrC.
  by split; first exact I; rewrite /flatten /lift addrK.
move=> a [on_arc aO].
have Ta : T0 a.
  split; first exact I.
  split.
  - have [t [range <-]] := on_arc.
    by rewrite /flatten (addrC x (t*:v)) addrK /strip /mkset /= value.
  by change (O (lift (flatten a))); rewrite /flatten /lift subrK.
exists T0,C,flatten,lift,Z; move=> k; constructor.
- exact: ((@norm_class_continuous R E E N N hN hN T0 flatten k
    (norm_diffeomorphism_forward_class (diffeo k))) a Ta).1.
- exact: diffeo k.
- exact straightened.
Qed.

Corollary allard_almgren_3_open_segment_smooth_submanifold :
  x != y -> @is_euclidean_smooth_submanifold R n 1 arc.
Proof.
move=> distinct.
have smooth := allard_almgren_3_open_segment_patch_smooth_submanifold (@openT X) distinct.
by rewrite setIT in smooth.
Qed.

End StraightArcSmooth.
