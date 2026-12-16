(** Allard and Almgren (1976), proof of 3(1), p. 89. For two
    distinct boundary points, choose the projector onto their
    connecting line. The compact radial test forces the support
    to lie on that line and identifies the tangent almost everywhere. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerProductUP
  InnerNormalization Hom FiniteCoordinates HilbertFormCompactness OrthonormalProjection OrthonormalFamilies
  MeasureUP MeasureBasic MeasureSupport MeasureSupportUP MeasureAlmostUP MeasureAlmostBasic RadonMeasureUP MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardOrthogonalProjectors AllardFirstVariationFunctional
  AllardStationaryEllipsoid.
From Allard1976 Require Import TwoBoundaryPointsLine.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TwoBoundaryPointsCarrier.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation dot := (@euclidean_inner_product R n).
Local Notation N := (inner_norm IP).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n 1).
Local Notation G := (projection_grassmann R n 1).
Local Notation P T := (set_val T : Hom E E).

Lemma allard_almgren_3_1_unit_boundary_direction (b c : X) :
  b != c -> exists (e : E) (T : G), N e = 1 /\
    P T (c-b) = c-b /\ forall y, P T y = dot y e *: e.
Proof.
move=> different.
have nonzero : (c-b : E) != 0 by rewrite subr_eq0 eq_sym.
pose e := inner_normalize IP (c-b).
pose frame (_ : 'I_1) := e.
have orthonormal : orthonormal_family dot frame.
  move=> i j; rewrite (ord1 i) (ord1 j) /frame eqxx.
  exact: (inner_normalize_square IP nonzero).
have projector := @frame_projector_orthogonal_projector R E dot IP n (@coordinate_basis R n)
  (@coordinate_basisP R n) 1 frame orthonormal.
pose T := projection_grassmann_of projector.
have project y : P T y = dot y e *: e by rewrite /T projection_grassmann_ofE frame_projectorE big_ord1.
have fixed_direction : P T e = e.
  by rewrite project (inner_normalize_square IP nonzero) scale1r.
exists e, T; split; first exact: inner_normalize_norm nonzero.
split; last exact: project.
have direction := inner_normalizeK IP nonzero.
change (N (c-b) *: e = c-b) in direction.
have projected_scale : P T (N (c-b) *: e) = N (c-b) *: e.
  by rewrite -(hom_as_linearE (P T)) linearZ hom_as_linearE fixed_direction.
by rewrite direction in projected_scale.
Qed.

Theorem allard_almgren_3_1_boundary_line_carrier (b c : X) (D r : R) (V : set GB -> \bar R) :
  b != c -> 0 < D -> 0 <= r -> 4*D*r^+2 <= 1/4 -> is_varifold V ->
  is_radon_measure (total_first_variation V) -> compact (measure_support (varifold_weight V)) ->
  (forall x, measure_support (varifold_weight V) x -> N (x-b) <= r) ->
  measure_support (total_first_variation V) `<=` [set b; c] ->
  exists (e : E) (T : G), N e = 1 /\ P T (c-b) = c-b /\
    measure_support (varifold_weight V) `<=` [set x : X | P T (x-b) = x-b] /\
    measure_almost_everywhere V [set z : GB | P T (z.1-b) = z.1-b /\ z.2 = T].
Proof.
move=> different D0 r0 small is_V radon_var compact_support ball boundary.
have [e [T [unit_e [fixed_c projector]]]] := @allard_almgren_3_1_unit_boundary_direction b c different.
have support_line x : measure_support (total_first_variation V) x -> P T (x-b) = x-b.
  move=> supported; have [->|->] := boundary x supported; last exact: fixed_c.
  by rewrite subrr linear0.
have concentrated := @allard_almgren_3_1_concentration_on_line R n T D r b V D0 r0 small is_V
  radon_var compact_support ball support_line.
pose line := [set x : X | P T (x-b) = x-b].
have line_closed : closed line.
  have equal : line = @allard_5_3_affine_plane R n 1 (b,T).
    apply/seteqP; split=> x.
    + move=> fixed; change (P T (b-x) = b-x).
      by rewrite -(opprB x b) -(hom_as_linearE (P T)) linearN hom_as_linearE fixed.
    + move=> fixed; change (P T (x-b) = x-b).
      by rewrite -(opprB b x) -(hom_as_linearE (P T)) linearN hom_as_linearE fixed.
  by rewrite equal; exact: allard_5_3_affine_plane_closed.
have measure_V := varifold_measure is_V.
have null : varifold_weight V (~` line) = 0%E.
  change (measure_almost_everywhere V [set z : GB | line z.1]).
  by apply: (measure_almost_everywhere_mono measure_V _ concentrated)=> z [on_line _].
have inside : measure_support (varifold_weight V) `<=` line.
  move=> x supported; apply: contrapT=> outside.
  have positive := (measure_support_neighborhood_law (measure_support_specification (varifold_weight V)) x).1 supported.
  exact: (positive (~` line) (closed_openC line_closed) outside null).
exists e, T; split; first exact: unit_e.
split; first exact: fixed_c.
by split.
Qed.

End TwoBoundaryPointsCarrier.
