(** OpenAI (2026), Lemmas 2.2–2.3, blueprint lt:new-tilt and
    lt:jacobian. The determinant of the identity minus a horizontal
    endomorphism is computed on its horizontal eigenframe. *)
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
From Federer Require Import LinearBasis FiniteBasisComparison FiniteSpans OrthonormalCapacityExtension
  OrthogonalInjectionSpaces BasisEigenvalueDeterminant EuclideanLinearMaps ExteriorDeterminant.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TiltDeterminant.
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
Local Notation detL F := (@euclidean_det R n (hom_as_linear F)).
Hypothesis mn : (m <= n)%N.
Variable S : G.

(** Source for [aer_horizontal_completion]: blueprint lt:new-tilt,
    item:lt:tilt:basis. Complete a horizontal frame to an orthonormal
    basis with the remaining vectors normal to the plane. *)
Lemma aer_horizontal_completion (u : 'I_m -> V) :
  orthonormal_family B u -> P S = frame_projector hB u ->
  exists d : 'I_n -> V,
    [ /\ is_basis d, orthonormal_family B d,
      forall i : 'I_m, d (widen_ord mn i) = u i &
      forall i : 'I_n, (m <= i)%N -> P S (d i) = 0 ].
Proof.
move=> orth frame.
have [d [od start]] := orthonormal_capacity_extension hB
  (finite_basis_independent basis) orth mn.
exists d; split=> //; first exact: (orthonormal_family_full_basis hB basis od).
move=> i high; rewrite frame frame_projectorE.
apply: big1=> j _.
have ne : i != widen_ord mn j.
  apply/eqP=> eqn; have same : (i:nat) = (j:nat) := congr1 val eqn.
  by move: high; rewrite same leqNgt ltn_ord.
by rewrite -(start j) od (negbTE ne) scale0r.
Qed.

(** Source for [aer_horizontal_determinant]: blueprint lt:new-tilt,
    item:lt:tilt:basis, by Federer (1969), 1.3.4, p. 16.
    The formula includes zero eigenvalues of the identity minus L. *)
Lemma aer_horizontal_determinant (L : H) (u : 'I_m -> V) (b : 'I_m -> R) :
  orthonormal_family B u -> P S = frame_projector hB u ->
  (forall x, L (P S x) = L x) -> (forall i, L (u i) = b i *: u i) ->
  detL (Id-L) = \prod_i (1-b i).
Proof.
move=> orth frame fixed eig.
have [d [basis_d _ start tail]] := aer_horizontal_completion orth frame.
pose c := fun j : nat => if (insub j : option 'I_m) is Some i then 1-b i else 1.
have first i : c (val (i : 'I_m)) = 1-b i by rewrite /c valK.
have last i : (m <= i)%N -> c i = 1.
  by move=> high; rewrite /c insubF //= ltnNge high.
have diagonal (i : 'I_n) : (Id-L) (d i) = c i *: d i.
  rewrite (linB (hom_eval_linear _)) hom_of_linearE.
  case: (ltnP i m)=> hi.
  - have eqn : i = widen_ord mn (Ordinal hi) by apply: val_inj.
    rewrite eqn start eig.
    change (u (Ordinal hi) - b (Ordinal hi) *: u (Ordinal hi) =
      c (val (Ordinal hi)) *: u (Ordinal hi)).
    by rewrite first scalerBl scale1r.
  by rewrite (last _ hi) -(fixed (d i)) (tail i hi) (lin0 (hom_linear L)) subr0 scale1r.
rewrite /euclidean_det (det_basis_independent (euclidean_two_nonzero R) basis basis_d).
rewrite (@basis_eigenvalue_determinant R (euclidean_two_nonzero R) V n d basis_d
  (hom_as_linear (Id-L)) (fun i => c i) diagonal).
have high : \prod_(i < m) c i = \prod_(i < n) c i.
  rewrite (big_ord_widen n c mn) big_mkcond.
  by apply: eq_bigr=> i _; case: ltnP=> // hi; rewrite last.
by rewrite -high; apply: eq_bigr=> i _; rewrite first.
Qed.

(** Source for [aer_tilt_determinant]: blueprint lt:new-tilt,
    item:lt:tilt:basis. The same horizontal eigenvalues determine
    the two traces and the square of the projection Jacobian. *)
Theorem aer_tilt_determinant (T : G) :
  exists b : 'I_m -> R,
    [ /\ forall i, 0 <= b i <= 1, aer_tilt S T = \sum_i b i,
      tr (hom_comp (aer_tilt_operator S T) (aer_tilt_operator S T)) =
        \sum_i (b i)^+2 &
      detL (Id-aer_tilt_operator S T) = \prod_i (1-b i) ].
Proof.
have [u [b [orth frame _ eig bounds]]] := aer_tilt_eigenframe S T.
pose L := aer_tilt_operator S T.
have fixed x : L (P S x) = L x by rewrite /L /aer_tilt_operator !hom_compE
  (orthogonal_projector_idempotent (projection_grassmannP S)).
exists b; split=> //.
- rewrite aer_tilt_trace (aer_horizontal_trace fixed frame).
  by apply: eq_bigr=> i _; rewrite eig (inner_scalel hB) orth eqxx /= mulr1.
- have same x : hom_comp L L (P S x) = hom_comp L L x by rewrite (hom_compE L L) fixed.
  rewrite (aer_horizontal_trace same frame).
  apply: eq_bigr=> i _; rewrite (hom_compE L L) /L eig
    (linZ (hom_linear (aer_tilt_operator S T))) eig !(inner_scalel hB).
  by rewrite orth eqxx /= mulr1 expr2.
exact: (aer_horizontal_determinant orth frame fixed eig).
Qed.
End TiltDeterminant.
