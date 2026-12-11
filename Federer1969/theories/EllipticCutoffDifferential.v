(** Federer (1969), 5.2.3, pp. 535–536: the part of a
    cutoff derivative falling on the scalar factor is rank one.
    Its Hilbert Hom norm is the product of the two lengths. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp lra ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates FieldCoordinateExpansion
  RealNormUP EuclideanInnerProduct EuclideanHomInnerCharts EuclideanRankOneInner CoordinateProjection
  InnerNorm InnerNormInequalities NormDifferentialScalarProduct NormDifferentialUP
  NormRegularity NormClassOneUP NormHigherCurveDerivativeUP CurrentMapDifferential Bilinear InnerProductUP
  HilbertFormCompactness EllipticRankOneBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section CutoffDifferential.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation Gx := (inner_norm_real_norm hX).
Local Notation Gy := (inner_norm_real_norm hY).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation u := (fun (Q : Hom X R^o) (y : Y) =>
  hom_comp (scalar_coefficient_linear_map y) Q).

(** Source for [elliptic_cutoff_rank_one_bound]: the estimates
    of |(D phi)theta| in the localized Gårding argument of
    Federer 5.2.3, p. 535, and the estimate for weak solutions
    on p. 536. The scalar covector is represented by its original
    Euclidean coefficients, so the Hilbert norm is the rank-one norm. *)
Lemma elliptic_cutoff_rank_one_bound (Q : Hom X R^o) (y : Y) (L : R) :
  0 <= L -> (forall x, `|Q x| <= L * NX x) -> NH (u Q y) <= L * NY y.
Proof.
move=> hL hQ.
pose w : X := [ffun i => Q (@coordinate_basis R m i)].
have hw x : Q x = euclidean_inner_product x w.
  have hsum := @field_coordinate_expansion R m x.
  have hQSum := congr1 (hom_as_linear Q) hsum.
  rewrite linear_sum in hQSum.
  rewrite hom_as_linearE in hQSum.
  transitivity (\sum_i (x i : R) * (Q (@coordinate_basis R m i) : R)).
  - rewrite -hQSum; apply: eq_bigr => i _; by rewrite linearZ hom_as_linearE.
  - by rewrite /euclidean_inner_product /w; apply: eq_bigr => i _; rewrite ffunE.
have hu : u Q y = euclidean_rank_one_hom w y.
  apply: hom_ext=> x.
  rewrite hom_compE.
  change (Q x *: y = euclidean_inner_product x w *: y).
  by rewrite hw.
have hwN : NX w <= L.
  have hBound := hQ w.
  rewrite (hw w) in hBound.
  have hGram := le_trans (ler_norm (euclidean_inner_product w w)) hBound.
  rewrite -(inner_norm_sqr hX w) in hGram.
  case: (ltP 0 (NX w))=> hPos.
  - by move: hGram; rewrite expr2 (ler_pM2r hPos).
  exact: le_trans hPos hL.
have hNorm : NH (u Q y) = NX w * NY y.
  apply: inner_norm_value; first exact: mulr_ge0 (inner_norm_nonnegative hX w)
    (inner_norm_nonnegative hY y).
  by rewrite -(inner_norm_sqr hH (u Q y)) hu elliptic_rank_one_norm_squared exprMn.
rewrite hNorm.
have hDiff : 0 <= L - NX w by rewrite subr_ge0.
have hProduct := mulr_ge0 hDiff (inner_norm_nonnegative hY y).
nra.
Qed.

(** Source for [elliptic_two_cutoff_differentials]: the gradients
    of phi f and phi squared times f in the second line of
    the calculation in Federer 5.2.3, p. 536. *)
Lemma elliptic_two_cutoff_differentials (U : X -> Prop)
    (phi : X -> R^o) (f : X -> Y) x (P : Hom X R^o) (D : Hom X Y) :
  has_norm_differential NX (fun a : R^o => `|a|) U phi x P ->
  has_norm_differential NX NY U f x D ->
  @current_map_differential R m k U (fun z => phi z *: f z) x =
    u P (f x) + phi x *: D /\
  @current_map_differential R m k U (fun z => (phi z ^+ 2) *: f z) x =
    (2 * phi x) *: u P (f x) + (phi x ^+ 2) *: D.
Proof.
move=> hP hD; split.
- apply: current_map_differential_unique.
  exact: (@norm_differential_scalar_product R X Y NX NY Gx Gy
    U phi f x P D hP hD).
have hPSq := @norm_differential_scalar_product R X R^o NX _ Gx hR
  U phi phi x P P hP hP.
have hSquare : (fun z => phi z *: phi z) = (fun z => phi z ^+ 2).
  apply: funext=> z; by rewrite expr2.
have hDerivSquare : scalar_vector_product_linear_term (phi x) (phi x) P P =
    (2 * phi x) *: P.
  apply: hom_ext=> z.
  rewrite /scalar_vector_product_linear_term hom_addE hom_compE !hom_scaleE.
  change (P z * phi x + phi x * P z = (2 * phi x) * P z).
  ring.
rewrite hSquare hDerivSquare in hPSq.
have h := @norm_differential_scalar_product R X Y NX NY Gx Gy
  U (fun z => phi z ^+ 2) f x ((2 * phi x) *: P) D hPSq hD.
apply: current_map_differential_unique.
have hEq : scalar_vector_product_linear_term (phi x ^+ 2) (f x) ((2 * phi x) *: P) D =
    (2 * phi x) *: u P (f x) + (phi x ^+ 2) *: D.
  apply: hom_ext=> z.
  rewrite /scalar_vector_product_linear_term !hom_addE !hom_scaleE !hom_compE hom_scaleE.
  change (((2 * phi x) * P z) *: f x + (phi x ^+ 2) *: D z =
    (2 * phi x) *: (P z *: f x) + (phi x ^+ 2) *: D z).
  by rewrite scalerA.
by rewrite -hEq.
Qed.
End CutoffDifferential.
