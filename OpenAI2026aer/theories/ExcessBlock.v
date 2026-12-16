(** OpenAI (2026), Section 5.3.
    The vertical trace and the mixed block in an orthonormal frame. *)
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

From OpenAI2026aer Require Import LiftBlocks HorizontalFrame.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessBlock.
Variables (R : realType) (n m j : nat).
Local Notation V := (R_n R n).
Local Notation T := (R_n R m).
Local Notation Z0 := (R_n R j).
Local Notation G := (projection_grassmann R n m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation BZ := (@euclidean_inner_product R j).
Local Notation hZ := (@euclidean_inner_productP R j).
Local Notation hT := (@euclidean_inner_productP R m).
Local Notation basis := (@coordinate_basisP R n).
Local Notation N := (inner_norm hB).
Local Notation NZ := (inner_norm hZ).
Local Notation NT := (inner_norm hT).
Local Notation P Q := (set_val (Q : G) : Hom V V).
Local Notation H := (Hom V V).
Local Notation IP := (hom_inner hB hB basis).
Local Notation tr := (@trace_Hom R (real_two_nonzero R) V (Finite.clone 'I_n _)
  (@coordinate_basis R n) basis).
Local Notation Id := (hom_of_linear (linear_id V)).
Local Notation perp Q := (Id - P Q).
Variables (Q S : G) (I0 : Hom Z0 V) (Z : Hom V Z0).
Local Notation tilt := (aer_tilt Q S).
Local Notation vblock D := (hom_comp I0 (hom_comp D Z)).
Local Notation orth := (@coordinate_basis_orthonormal R n).
Local Notation u := (@coordinate_basis R n).
Local Notation w i := (Z (P S (u i))).
Hypothesis adj : forall v x, B (I0 v) x = BZ v (Z x).
Hypothesis cover : forall x, I0 (Z x) = perp Q x.

(** Source for [aer_excess_trace]: blueprint eq:lt:height-normal.
    Compute the trace on the projections of a fixed orthonormal
    basis. The multiplier derivative need not be symmetric. *)
Lemma aer_excess_trace (D : Hom Z0 Z0) :
    IP (vblock D) (P S) = \sum_(i < n) BZ (D (w i)) (w i).
Proof.
rewrite -(aer_tangent_block_trace S (vblock D))
  (trace_orthonormal hB basis basis orth).
apply: eq_bigr=> i _.
by rewrite /aer_tangent_block !hom_compE
  (orthogonal_projector_symmetric (projection_grassmannP S)) adj.
Qed.

(** Source for [aer_excess_trace_tilt]: blueprint eq:lt:height-normal.
    With the identity on the normal space this trace is the tilt. *)
Lemma aer_excess_trace_tilt : tilt = \sum_(i < n) NZ (w i)^+2.
Proof.
have eqn : perp Q = vblock (hom_of_linear (linear_id Z0)).
  by apply: hom_ext=> x; rewrite !hom_compE hom_of_linearE -cover.
rewrite aer_tilt_swap eqn aer_excess_trace.
by apply: eq_bigr=> i _; rewrite hom_of_linearE inner_norm_sqr.
Qed.

(** Source for [aer_excess_trace_error]: blueprint eq:ex:multiplier-bounds.
    An error in the normal derivative gives the same relative
    error in the pairing with the vertical block. *)
Theorem aer_excess_trace_error (D : Hom Z0 Z0) (c d : R) :
    (forall x, NZ (D x-c *: x) <= d*NZ x) ->
    `|IP (vblock D) (P S)-c*tilt| <= d*tilt.
Proof.
move=> err; rewrite aer_excess_trace aer_excess_trace_tilt !mulr_sumr -sumrB.
apply: (le_trans (ler_norm_sum _ _ _)); apply: ler_sum=> i _.
rewrite [in c*_]inner_norm_sqr -(inner_scalel hZ) -(bilBl (inner_bilinear hZ)).
apply: (le_trans (inner_cauchy hZ _ _)).
by rewrite expr2 mulrA; apply: (ler_wpM2r (inner_norm_nonnegative hZ _) (err _)).
Qed.

Variables (E : Hom T V) (F : Hom V T).
Hypotheses (frame : aer_horizontal_frame Q E F)
  (zero : forall y, P Q y = y -> Z y = 0)
  (contract : forall x, NZ (Z x) <= N x).
Local Notation M := (hom_comp Z (hom_comp (P S) E)).
Local Notation rad y := (aer_radial_defect S (E y)).

(** Source for [aer_excess_mixed_radial]: blueprint
    eq:lt:height-normal and eq:ex:multiplier-bounds. The radial
    defect controls the mixed block before integration. *)
Theorem aer_excess_mixed_radial y :
    NZ (M y)^+2 <= rad y <= tilt * NT y^+2.
Proof.
apply/andP; split.
- have le := contract (E y-P S (E y)).
  rewrite (linB (hom_linear Z)) (zero (aer_horizontal_fixed frame y)) sub0r
    inner_normN in le.
  rewrite !hom_compE /aer_radial_defect /aer_tilt_form -(inner_norm_sqr hB).
  exact (lerXn2r 2 (inner_norm_nonnegative hZ _) (inner_norm_nonnegative hB _) le).
have le := (@aer_radial_defect_tilt R n m Q S (E y) (aer_horizontal_fixed frame y)).1.
by rewrite (aer_horizontal_length frame) in le.
Qed.

(** Source for [aer_excess_mixed_size]: blueprint eq:lt:normal-error.
    The norm of the mixed block is at most the square root
    of the tilt. *)
Lemma aer_excess_mixed_size :
    @euclidean_operator_norm R m j M <= Num.sqrt tilt.
Proof.
apply: (@hom_operator_norm_least R T Z0 _ _ hT hZ m _
  (@coordinate_basisP R m) _ _ (sqrtr_ge0 _))=> y.
have /andP[a b] := aer_excess_mixed_radial y.
have hi := ler_wsqrtr (le_trans a b).
by rewrite sqrtr_sqr (ger0_norm (inner_norm_nonnegative hZ _))
  (@sqrtrM R _ _ (andP (aer_tilt_trace_square Q S).1).1)
  sqrtr_sqr (ger0_norm (inner_norm_nonnegative hT _)) in hi.
Qed.
End ExcessBlock.
