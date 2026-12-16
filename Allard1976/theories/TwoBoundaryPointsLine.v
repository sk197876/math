(** Allard and Almgren (1976), proof of 3(1), p. 89. The
    vanishing normal terms identify the line containing the
    weight and its tangent at almost every point. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  InnerProductUP Bilinear Hom FiniteCoordinates HilbertFormCompactness OrthonormalProjection OrthonormalFamilies
  MeasureUP MeasureBasic MeasureSupport MeasureAlmostUP MeasureAlmostBasic RadonMeasureUP MetricClosedBalls
  MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardOrthogonalProjectors AllardOrthogonalComplement
  AllardProjectionGapDecomposition AllardFirstVariation AllardFirstVariationFunctional.
From Allard1976 Require Import TwoBoundaryPointsRadialTest TwoBoundaryPointsConcentration.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TwoBoundaryPointsLine.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation dot := (@euclidean_inner_product R n).
Local Notation N := (inner_norm IP).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n 1).
Local Notation G := (projection_grassmann R n 1).
Local Notation P S := (set_val S : Hom E E).

Lemma allard_almgren_3_1_unit_line_projector (S : G) (e : E) :
  N e = 1 -> P S e = e -> forall y : E, P S y = dot y e *: e.
Proof.
move=> unit_e fixed_e y.
have [u [ho frame_S]] := projection_grassmann_frame S.
pose a := u ord0.
have projector v : P S v = dot v a *: a by rewrite frame_S frame_projectorE big_ord1.
pose c := dot e a.
have direction : e = c*:a by rewrite -{1}fixed_e projector.
have inner_e : dot e e = 1.
  by move: (inner_norm_sqr IP e); rewrite unit_e expr1n=> ->.
have inner_a : dot a a = 1 by rewrite /a ho eqxx.
have square : c*c = 1.
  have pair_eq := congr2 dot direction direction.
  rewrite (bilZl (inner_bilinear IP)) (bilZr (inner_bilinear IP)) inner_a in pair_eq.
  change (dot e e = c*(c*1)) in pair_eq.
  rewrite mulr1 in pair_eq.
  exact: (etrans (esym pair_eq) inner_e).
have pairing : dot y e = c*dot y a by rewrite {1}direction (bilZr (inner_bilinear IP)).
have scalar : (c*dot y a)*c = dot y a by rewrite mulrAC square mul1r.
by rewrite projector pairing {1}direction scalerA scalar.
Qed.

Theorem allard_almgren_3_1_concentration_on_line (T : G) (D r : R) (a : X) (V : set GB -> \bar R) :
  0 < D -> 0 <= r -> 4*D*r^+2 <= 1/4 -> is_varifold V ->
  is_radon_measure (total_first_variation V) -> compact (measure_support (varifold_weight V)) ->
  (forall x, measure_support (varifold_weight V) x -> N (x-a) <= r) ->
  (forall x, measure_support (total_first_variation V) x -> P T (x-a) = x-a) ->
  measure_almost_everywhere V [set z : GB | P T (z.1-a) = z.1-a /\ z.2 = T].
Proof.
move=> D0 r0 small is_V radon_var compact_support ball boundary.
pose Q := orthogonal_projector_perp (P T).
have [g [Dg [test_g [zero_g agreement]]]] := @allard_almgren_3_1_compact_radial_test R n Q D a
  (measure_support (varifold_weight V)) compact_support.
have vanish x : measure_support (total_first_variation V) x -> g x = 0.
  move=> supported; apply: zero_g.
  by rewrite /Q orthogonal_projector_perpE (boundary x supported) subrr.
have concentrated := @allard_almgren_3_1_radial_test_concentration R n T D r a V g Dg
  D0 r0 small is_V radon_var test_g vanish (fun x support_x => conj (ball x support_x) (agreement x support_x)).
apply: (measure_almost_everywhere_mono (varifold_measure is_V) _ concentrated).
move=> z [normal_position [e [unit_e [tangent_e normal_e]]]].
have on_T v : Q v = 0 -> P T v = v.
  by rewrite /Q orthogonal_projector_perpE; move/eqP; rewrite subr_eq0 eq_sym=> /eqP.
split; first exact: on_T.
apply: projection_grassmann_ext; apply: hom_ext=> y.
by rewrite (@allard_almgren_3_1_unit_line_projector z.2 e unit_e tangent_e)
  (@allard_almgren_3_1_unit_line_projector T e unit_e (on_T e normal_e)).
Qed.

End TwoBoundaryPointsLine.
