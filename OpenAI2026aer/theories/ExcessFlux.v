(** OpenAI (2026), Section 5.3 and Lemma 6.2.
    The same flux occurs in the height identity and in the
    comparison with the radial term of the excess. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerProductUP InnerProductLaws Bilinear Hom HomInner
  MetricSubsetBackground InnerMetric HilbertFormCompactness HomNormBound InnerNorm InnerCauchy OrthonormalFamilies.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition.
From Federer Require Import TensorUP HomSpaceTopology TraceDefinition TraceCyclic
  AdjointUP Adjoint HomInnerCoordinates HomInnerTrace EuclideanHomOperator.
From OpenAI2026aer Require Import RadialProjection TiltBlock TiltSpectrum.

From Federer Require Import RealNormUP InnerNormInequalities HomOperatorNorm.

From OpenAI2026aer Require Import LiftBlocks HorizontalFrame ExcessBlock.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessFlux.
Variables (R : realType) (m j : nat).
Local Notation T := (R_n R m).
Local Notation Z0 := (R_n R j).
Local Notation BZ := (@euclidean_inner_product R j).
Local Notation hZ := (@euclidean_inner_productP R j).
Local Notation hT := (@euclidean_inner_productP R m).
Local Notation NZ := (inner_norm hZ).
Local Notation NT := (inner_norm hT).
Variables (s g G : R) (v : Z0) (u b : T) (M : Hom T Z0).
Local Notation f := (g*BZ v (M u)/s).
Local Notation grad := (G *: b - (g/s) *: u).

(** Source for [aer_excess_flux_split]: blueprint eq:lt:height-normal
    and eq:pk:flux-lower. The derivative of the cut-off contributes
    the first term. *)
Lemma aer_excess_flux_split :
    BZ (2 *: v) (M grad) = G*BZ (2 *: v) (M b) - 2*f.
Proof.
rewrite (linB (hom_linear M)) !(linZ (hom_linear M))
  (bilBr (inner_bilinear hZ)) !(inner_scaler hZ) !(inner_scalel hZ).
by ring.
Qed.

(** Source for [aer_excess_flux_square]: blueprint eq:pk:flux-lower.
    The scalar weight includes the factor by which the measure
    is rescaled. *)
Theorem aer_excess_flux_square (e : R) :
    NZ (M u)^+2 <= e*NT u^+2 ->
    f^+2 <= (g*(NZ v/s)^+2) * (g*(NT u^+2*e)).
Proof.
move=> size.
have le := inner_cauchy_squared hZ v (M u).
rewrite -!(inner_norm_sqr hZ) in le.
have sq := le_trans le (ler_wpM2l (sqr_ge0 _) size).
have eqn : (g*(NZ v/s)^+2) * (g*(NT u^+2*e)) =
    (g/s)^+2*(NZ v^+2*(e*NT u^+2)) by ring.
by rewrite eqn [g*_/s]mulrAC exprMn; apply: (ler_wpM2l (sqr_ge0 _)).
Qed.

(** Source for [aer_excess_flux_radial]: blueprint ex:new-multipliers.
    Use the square of the multiplier itself for the correction
    term in the radial estimate. *)
Theorem aer_excess_flux_radial (r a w : R) :
    0 < s -> 0 <= g -> NZ (M u)^+2 <= r -> NZ v^+2 <= a ->
    4*w*s^+2*f <= s^+2*(g*r)+4*w^+2*(g*a).
Proof.
move=> sp gn bound len.
have sq := inner_nonnegative hZ (s *: M u-(2*w) *: v).
rewrite (bilBl (inner_bilinear hZ)) !(bilBr (inner_bilinear hZ))
  !(inner_scalel hZ) !(inner_scaler hZ) (inner_symmetric hZ (M u) v)
  -!(inner_norm_sqr hZ) in sq.
have le : 4*w*s*BZ v (M u) <= s^+2*r+4*w^+2*a.
  apply: (le_trans _ (lerD (ler_wpM2l (sqr_ge0 _) bound)
    (ler_wpM2l (mulr_ge0 (ler0n R 4) (sqr_ge0 _)) len))).
  rewrite -subr_ge0.
  suff -> : s^+2*NZ (M u)^+2 + 4*w^+2*NZ v^+2-4*w*s*BZ v (M u) =
      s*(s*NZ (M u)^+2)-s*(2*w*BZ v (M u))-
        (2*w*(s*BZ v (M u))-2*w*(2*w*NZ v^+2)) by [].
  by ring.
have eqn : 4*w*s^+2*f = g*(4*w*s*BZ v (M u)) by field; rewrite gt_eqF.
rewrite eqn; apply: (le_trans (ler_wpM2l gn le)).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End ExcessFlux.
