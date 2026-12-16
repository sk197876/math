(** OpenAI (2026), §2, blueprint lt:new-projection-field.
    Compute a vector valued trace in a moving tangent frame. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals constructive_ereal ereal lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneNormalization NormOperatorNormUP ContinuousOperatorUP
  NormRegularity NormRegularityDerivativeField NormRegularityLinearMaps NormRegularityBilinear
  NormBoundedBilinearUP ContinuousMultilinearUP ContinuousMultilinearSealed
  ContinuousMultilinearOne ContinuousMultilinearNorm
  NormSecondDifferenceUP NormSecondDifferenceEstimate NormSecondDifferenceSymmetry
  NormDifferentialBilinearProduct.

From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws InnerNorm InnerNormInequalities EuclideanHomOperator FiniteCoordinates TangentConeUP
  NormalConeUP NormFiniteLinearBound PartialFunctionUP NormClassOneUP NormRegularityFiniteSum
  NormRegularityOperations EuclideanSubmanifoldUP CriticalManifoldClassLaws
  CriticalRelativeDifferentialLaws RelativeClassUP HomSpaceTopology.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteMeanCurvature
  AllardFiniteTangentProjector.
From KolasinskiMenne2017 Require Import ProjectionDerivativePairing SecondFundamentalFormProjector SecondFormNorm.
From MK2 Require Import HeightNearestSecondOperator HeightCurvatureSecondForm
  HeightProjectorPairings HeightCurvatureBound.
From OpenAI2026aer Require Import TangentRegularity OperatorCalculus.
From Federer Require Import GrassmannSubspaces GrassmannHomogeneousSpace.

From Federer Require Import NormDifferentialLocal NormDifferentialDirectional.
From MK2 Require Import HeightNearestIdentity.
From OpenAI2026aer Require Import TangentTensor TensorDerivative.

From Federer Require Import OrthonormalFamilies LinearBasis NormDifferentialFiniteCalculus
  NormDifferentialLocal NormDifferentialDirectional.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors AllardGrassmann.
From OpenAI2026aer Require Import ShapeTrace TiltDeterminant.
From OpenAI2026aer Require Import Codazzi.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TensorTrace.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation GO := (@euclidean_operator_norm_is_norm R n n).
Local Notation OJ := (@mk2_height_second_operator_norm R n).
Local Notation GJ := (@mk2_height_second_operator_norm_is_norm R n).
Local Notation swap := (@mk2_height_swap_linear R n).
Local Notation iota := (@coordinate_basis R n).
Local Notation basis := (@coordinate_basisP R n).
Variable S : set E.
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation Tan y := (norm_tangent_cone N S y).
Local Notation Nor y := (inner_normal_cone N B S y).
Local Notation isForm y b := (@is_local_second_fundamental_form R n S y b).
Local Notation opH := (@aer_endomorphism_norm R n).
Local Notation opJ := (@mk2_height_second_operator_normP R n).
Local Notation evalH := (@aer_apply_differential R E E N N GN GN ON GO opH E N GN).
Local Notation evalJ := (@aer_apply_differential R E H N ON GN GO OJ GJ opJ E N GN).
Local Notation fixH := (@aer_fixed_differential R E E N N GN GN ON GO opH E N GN).
Local Notation fixJ := (@aer_fixed_differential R E H N ON GN GO OJ GJ opJ E N GN).
Local Notation orth := (@coordinate_basis_orthonormal R n).
Local Notation ex := (@orthonormal_expansion R E B hB n).

(** Source for [aer_tensor_trace]: blueprint lt:new-projection-field,
    eq:lt:pf:mean. Trace over the full space in its coordinate basis. *)
Definition aer_tensor_trace (L : J) := \sum_i L (iota i) (iota i).

(** Source for [aer_tensor_trace_expansion]: blueprint
    lt:new-projection-field, eq:lt:pf:mean. Expand the first variable
    in the second orthonormal basis. *)
Lemma aer_tensor_trace_expansion (L : J) (v : E) (d : 'I_n -> E) :
  is_basis d -> orthonormal_family B d ->
  L v v = \sum_i B v (d i) *: L (d i) v.
Proof.
move=> bd od.
rewrite -[L v](hom_as_linearE L) {1}(@ex d bd od v) linear_sum.
pose ev := @HomMap R H E (fun A => A v) (asboolT (hom_eval_linear v)).
change (ev (\sum_i hom_as_linear L (B v (d i) *: d i)) = \sum_i B v (d i) *: L (d i) v).
rewrite -(hom_as_linearE ev) linear_sum.
by apply: eq_bigr=> i _; rewrite !linearZ.
Qed.

(** Source for [aer_tensor_trace_independent]: blueprint
    lt:new-projection-field, item:lt:pf:h. Reverse the order of
    summation and use the symmetry of the inner product. *)
Lemma aer_tensor_trace_independent (L : J) (d : 'I_n -> E) :
  is_basis d -> orthonormal_family B d ->
  aer_tensor_trace L = \sum_i L (d i) (d i).
Proof.
move=> bd od; rewrite /aer_tensor_trace.
under eq_bigr do rewrite (aer_tensor_trace_expansion L _ bd od).
rewrite exchange_big; apply: eq_bigr=> i _.
rewrite -[L (d i) (d i)](hom_as_linearE (L (d i))) {4}(@ex iota basis orth (d i)).
rewrite linear_sum; apply: eq_bigr=> j _.
by rewrite (inner_symmetric hB) linearZ hom_as_linearE.
Qed.
(** Source for [aer_tensor_trace_tangent]: blueprint
    lt:new-projection-field, item:lt:pf:h. The terms of the
    normal completion vanish separately. *)
Lemma aer_tensor_trace_tangent (P : projection_grassmann R n m)
    (L : J) (e : 'I_m -> E) :
  (m <= n)%N -> orthonormal_family B e ->
  (set_val P : H) = frame_projector hB e ->
  (forall z, (set_val P : H) z = 0 -> L z z = 0) ->
  aer_tensor_trace L = \sum_i L (e i) (e i).
Proof.
move=> mn oe frame vanish.
have [d [bd od start tail]] := @aer_horizontal_completion R n m mn P e oe frame.
pose a j := if (insub j : option 'I_n) is Some i then L (d i) (d i) else 0.
have diag i : a (val (i : 'I_n)) = L (d i) (d i) by rewrite /a valK.
have first i : a (val (i : 'I_m)) = L (e i) (e i).
  by have h := diag (widen_ord mn i); rewrite start in h.
have high : \sum_(i < m) a i = \sum_(i < n) a i.
  rewrite (big_ord_widen n a mn) big_mkcond.
  apply: eq_bigr=> i _; case: ltnP=> // hi.
  by rewrite diag (vanish _ (tail i hi)).
rewrite (aer_tensor_trace_independent L bd od).
by rewrite -(eq_bigr _ (fun i _ => diag i)) -high; apply: eq_bigr=> i _; rewrite first.
Qed.
(** Source for [aer_tensor_trace_linear]: blueprint
    lt:new-projection-field, eq:lt:pf:mean. *)
Lemma aer_tensor_trace_linear : linear aer_tensor_trace.
Proof.
move=> c F G; rewrite /aer_tensor_trace /= scaler_sumr -big_split /=.
apply: eq_bigr=> i _.
exact: (hom_eval_linear (iota i) c (F (iota i)) (G (iota i))).
Qed.

(** Source for [aer_trace_map]: blueprint lt:new-projection-field,
    item:lt:pf:h. The trace is taken before differentiation. *)
Definition aer_trace_map := @HomMap R J E aer_tensor_trace (asboolT aer_tensor_trace_linear).

(** Source for [aer_trace_map_bound]: blueprint lt:new-projection-field,
    item:lt:pf:class. Bound the operator by the ambient dimension. *)
Lemma aer_trace_map_bound : norm_bounded_linear OJ N aer_trace_map.
Proof.
exists n%:R; split; first exact: ler0n.
move=> F.
apply: (le_trans (real_seminorm_sum GN.1 (fun i => F (iota i) (iota i)))).
have cn : \sum_(i < n) OJ F = n%:R * OJ F by rewrite sumr_const card_ord mulr_natl.
rewrite -cn; apply: ler_sum=> i _.
have unit : N (iota i) = 1 by apply: inner_norm_value; rewrite ?ler01 // orth eqxx expr1n.
have step := norm_operator_bound (opJ F) (iota i).
have top := norm_operator_bound (opH (F (iota i))) (iota i).
by rewrite unit !mulr1 in step top; exact: le_trans top step.
Qed.
End TensorTrace.
