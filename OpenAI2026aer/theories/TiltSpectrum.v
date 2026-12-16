(** OpenAI (2026), Lemma 2.2, blueprint lt:new-tilt.
    Diagonalisation of the horizontal block. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerProductUP InnerProductLaws Bilinear Hom HomInner
  MetricSubsetBackground InnerMetric HilbertFormCompactness HomNormBound InnerNorm InnerCauchy OrthonormalFamilies.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition.
From Federer Require Import TensorUP HomSpaceTopology TraceDefinition TraceCyclic
  AdjointUP Adjoint HomInnerCoordinates HomInnerTrace EuclideanHomOperator HomOperatorNorm InnerNormInequalities.
From OpenAI2026aer Require Import RadialProjection TiltBlock.
From MK2 Require Import HeightShapeEigenbasis.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section TiltSpectrum.
Variables (R : realType) (n m : nat).
Local Notation V := (R_n R n).
Local Notation G := (projection_grassmann R n m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hb := (inner_bilinear hB).
Local Notation basis := (@coordinate_basisP R n).
Local Notation N := (inner_norm hB).
Local Notation P T := (set_val (T : G) : Hom V V).
Local Notation H := (Hom V V).
Local Notation IP := (hom_inner hB hB basis).
Local Notation hIP := (hom_inner_productP hB hB basis).
Local Notation tr := (@trace_Hom R (real_two_nonzero R) V (Finite.clone 'I_n _)
  (@coordinate_basis R n) basis).
Local Notation Id := (hom_of_linear (linear_id V)).
Local Notation perp T := (Id - P T).
Local Notation ON := (@euclidean_operator_norm R n n).
Variables S T : G.
Local Notation F := (aer_tilt_operator S T).
Local Notation e := (aer_tilt S T).
Local Notation M := (aer_mixed_operator S T).
Local Notation hs := (projection_grassmannP S).
Local Notation ht := (projection_grassmannP T).
(** Source for [aer_tilt_eigenframe]: blueprint lt:new-tilt,
    item:lt:tilt:basis. Apply Federer (1969), 1.7.3, p. 29, on the
    horizontal space in the form used for the shape operator in
    Kolasiński, Lemma 4.7. *)
Theorem aer_tilt_eigenframe :
  exists (u : 'I_m -> V) (b : 'I_m -> R),
    [ /\ orthonormal_family B u, P S = frame_projector hB u,
      forall i, P S (u i) = u i, forall i, F (u i) = b i *: u i &
      forall i, 0 <= b i <= 1 ].
Proof.
have fixed x : P S (F x) = F x by rewrite /aer_tilt_operator !hom_compE
  (orthogonal_projector_idempotent hs).
have [u [b [orth [frame eig]]]] := @mk2_height_shape_tangent_eigenbasis R n m
  (P S) F hs fixed (aer_tilt_symmetric S T).
have proj i : P S (u i) = u i.
  rewrite frame frame_projectorE (bigD1 i) //= orth eqxx /= scale1r.
  rewrite big1 ?addr0 // => j ne; by rewrite orth eq_sym (negbTE ne) scale0r.
exists u, b; split=> // i.
have low := (aer_tilt_positive S T (u i)).2.
by rewrite (eig i) (inner_scalel hB) proj inner_norm_sqr orth eqxx /= mulr1 in low.
Qed.

(** Source for [aer_horizontal_trace]: blueprint lt:new-tilt,
    item:lt:tilt:e. A map which vanishes on the normal space may
    be traced in a frame of the horizontal space. *)
Lemma aer_horizontal_trace (L : H) (u : 'I_m -> V) :
  (forall x, L (P S x) = L x) -> P S = frame_projector hB u ->
  tr L = \sum_i B (L (u i)) (u i).
Proof.
move=> agree frame.
have eqn : hom_comp L (P S) = L by apply: hom_ext=> x; rewrite hom_compE agree.
have trace := (allard_2_3_5 hs L).2.
by rewrite eqn frame frame_projector_hom_inner in trace.
Qed.

(** Source for [aer_tilt_eigenvalues]: blueprint lt:new-tilt,
    item:lt:tilt:basis and item:lt:tilt:e. The three sums use
    the same basis. *)
Theorem aer_tilt_eigenvalues :
  exists (u : 'I_m -> V) (b : 'I_m -> R),
    [ /\ orthonormal_family B u, forall i, 0 <= b i <= 1,
      e = \sum_i b i, tr (hom_comp F F) = \sum_i (b i)^+2 &
      forall Y : H, tr (hom_comp Y F) = \sum_i b i * B (Y (u i)) (u i) ].
Proof.
have [u [b [orth frame _ eig bounds]]] := aer_tilt_eigenframe.
have fixed x : F (P S x) = F x by rewrite /aer_tilt_operator !hom_compE
  (orthogonal_projector_idempotent hs).
have formula Y : tr (hom_comp Y F) = \sum_i b i * B (Y (u i)) (u i).
  have agree x : hom_comp Y F (P S x) = hom_comp Y F x by rewrite (hom_compE Y F) fixed.
  rewrite (aer_horizontal_trace agree frame).
  by apply: eq_bigr=> i _; rewrite hom_compE eig (linZ (hom_linear Y)) (inner_scalel hB).
exists u, b; split=> //.
- rewrite aer_tilt_trace (aer_horizontal_trace fixed frame).
  by apply: eq_bigr=> i _; rewrite eig (inner_scalel hB) orth eqxx /= mulr1.
rewrite formula; apply: eq_bigr=> i _.
by rewrite eig (inner_scalel hB) orth eqxx /= mulr1 expr2.
Qed.
(** Source for [aer_tilt_trace_square]: blueprint lt:new-tilt,
    item:lt:tilt:e. Each eigenvalue is bounded both by one and by
    their sum. *)
Lemma aer_tilt_trace_square :
  0 <= e <= m%:R /\ tr (hom_comp F F) <= Num.min e (e^+2).
Proof.
have [u [b [_ bounds sum square _]]] := aer_tilt_eigenvalues.
have b0 i := (andP (bounds i)).1.
have high i : b i <= e.
  rewrite sum (bigD1 i) //= lerDl; by apply: sumr_ge0=> j _.
split.
- rewrite sum; apply/andP; split; first by apply: sumr_ge0=> i _.
  have one : \sum_(i < m) (1:R) = m%:R by rewrite sumr_const card_ord.
  by rewrite -one; apply: ler_sum=> i _; exact: (andP (bounds i)).2.
rewrite square le_min; apply/andP; split.
- rewrite sum; apply: ler_sum=> i _.
  by have /andP[lo hi] := bounds i; rewrite expr2; nra.
rewrite expr2 [in leRHS]sum mulr_sumr.
by apply: ler_sum=> i _; rewrite expr2; apply: (ler_wpM2r (b0 i)); rewrite -sum high.
Qed.

(** Source for [aer_tilt_trace_test]: blueprint lt:new-tilt,
    item:lt:tilt:e. Only the operator norm of the derivative of
    the test field occurs. *)
Theorem aer_tilt_trace_test (Y : H) :
  `|tr (hom_comp Y F)| <= ON Y * e.
Proof.
have [u [b [orth bounds sum _ formula]]] := aer_tilt_eigenvalues.
rewrite formula sum mulr_sumr.
apply: le_trans (ler_norm_sum _ _ _) _; apply: ler_sum=> i _.
have unit : N (u i) = 1.
  by apply: inner_norm_value; [exact: ler01 | rewrite orth eqxx /= expr1n].
have le := hom_operator_norm_bound hB hB basis Y (u i); rewrite unit mulr1 in le.
have small := inner_cauchy hB (Y (u i)) (u i); rewrite unit mulr1 in small.
have lo := (andP (bounds i)).1.
by rewrite normrM (ger0_norm lo) [leRHS]mulrC; exact: (ler_wpM2l lo (le_trans small le)).
Qed.

(** Source for [aer_tilt_codimension]: blueprint lt:new-tilt,
    item:lt:tilt:e. Take the trace after interchanging the two
    factors of the projection product by cyclicity. *)
Lemma aer_tilt_codimension : e <= n%:R - m%:R.
Proof.
pose Y := hom_comp (perp T) (hom_comp (P S) (perp T)).
have swap : e = tr Y.
  rewrite /Y (trace_cyclic _ _ (perp T) (hom_comp (P S) (perp T))).
  rewrite /aer_tilt (inner_symmetric hIP) (allard_2_3_5 hs (perp T)).2
    (trace_cyclic _ _ (perp T) (P S)).
  congr (tr _); by apply: hom_ext=> x; rewrite !hom_compE aer_perpendicular_idempotent.
have orth := @coordinate_basis_orthonormal R n.
have dim : tr (perp T) = n%:R-m%:R.
  have [_ _ trT] := ht.
  have one : \sum_(i < n) (1:R) = n%:R by rewrite sumr_const card_ord.
  rewrite -one -trT !(trace_orthonormal hB basis basis orth) -sumrB.
  by apply: eq_bigr=> i _; rewrite aer_perpendicularE (bilBl hb) orth eqxx.
rewrite swap -dim !(trace_orthonormal hB basis basis orth).
apply: ler_sum=> i _.
pose x := coordinate_basis R i.
have low := (andP (aer_radial_defect_bounds S (perp T x))).1.
rewrite /aer_radial_defect aer_tilt_formE
  (aer_perpendicular_symmetric T x) aer_perpendicular_idempotent subr_ge0 in low.
by rewrite /Y !hom_compE aer_perpendicular_symmetric (inner_symmetric hB x (perp T x)) in low *.
Qed.

(** Source for [aer_mixed_trace]: blueprint lt:new-tilt,
    item:lt:tilt:mixed. The square of the norm of the mixed block is
    the difference of the two traces. *)
Lemma aer_mixed_trace :
  (hom_norm hB hB basis M)^+2 = e-tr (hom_comp F F) /\
  (hom_norm hB hB basis M)^+2 <= e.
Proof.
have orth := @coordinate_basis_orthonormal R n.
have formula : (hom_norm hB hB basis M)^+2 = e-tr (hom_comp F F).
  rewrite (aer_tilt_trace S T) inner_norm_sqr
    (hom_inner_orthonormal_sum hB hB basis basis orth)
    !(trace_orthonormal hB basis basis orth) -sumrB.
  apply: eq_bigr=> i _.
  by rewrite (aer_mixed_pairing S T (coordinate_basis R i) (coordinate_basis R i))
    (hom_compE F F) (aer_tilt_symmetric S T (F (coordinate_basis R i)) (coordinate_basis R i)).
split=> //; rewrite formula.
have [u [b [_ _ _ sq _]]] := aer_tilt_eigenvalues.
have nonneg : 0 <= tr (hom_comp F F) by rewrite sq; apply: sumr_ge0=> i _; exact: sqr_ge0.
lra.
Qed.
End TiltSpectrum.
