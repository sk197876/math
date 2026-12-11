(** Federer (1969), 2.4.12, pp. 87-88, and 5.2.7, p. 542, supporting
    5.2.11, pp. 548-549: laws of the convolution
      (f * K)(x) = int B(f(x - w), K(w)) dL^m w
    used in the proof of L(chi * E) = chi.
    - A bounded linear map T commutes with the integral, the target being
      separable (2.4.12).
    - The convolution depends only on the values of K on R^m ~ {0}, and it
      is linear in the kernel.
    - The coordinate formula S of 5.2.11, p. 547, commutes with sums and
      integrals (scalar multiples: elliptic_symbol_core_scale). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  InnerProductUP InnerNormInequalities EuclideanInnerProduct
  CoordinateProjection InnerNorm HilbertFormCompactness FiniteCoordinates
  RealNormUP NormMetric NormDifferentialUP CompleteMetricUP
  VectorDaniellHypotheses EuclideanLebesgueDimensions
  EuclideanLinearGroupCovariance MeasurableFunctionUP MeasureUP
  MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP PartialFunctionBasic
  MeasureVectorIntegralUP MeasureVectorIntegralAlmostEquality
  TotalVectorIntegralFiniteSum TotalVectorIntegralLinearImage
  MeasureVectorIntegralZero TotalVectorIntegralArithmetic
  TotalLoneLinearImage FiniteNormMetricPolish EuclideanCoordinateMetric
  EuclideanCoordinateTopology EssentialKernelConvolutionUP
  LocalUniquenessExample SymmetricForms EllipticSystemForms
  EllipticSymbolOperator EllipticSymbolProfile.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [vector_integral_linear_map]: Federer 2.4.12, pp. 87-88:
    if int u = y and T is a bounded linear map into a separable normed
    space, then int T o u = T y. *)
Lemma vector_integral_linear_map (R : realType) (X : choiceType)
    (Y Z : lmodType R) (NY : Y -> R) (NZ : Z -> R)
    (hNY : is_real_norm NY) (hNZ : is_real_norm NZ)
    (hSepZ : is_separable_normed_space hNZ)
    (mu : set X -> \bar R) (hm : is_measure mu) (T : Y -> Z) (C : R)
    (u : X -> Y) (y : Y) :
  linear T -> 0 <= C -> (forall z, NZ (T z) <= C * NY z) ->
  is_measure_vector_integral mu
    (partial_function_total (fun x => (u x : real_norm_metric_space hNY))) y ->
  is_measure_vector_integral mu
    (partial_function_total (fun x => (T (u x) : real_norm_metric_space hNZ)))
    (T y).
Proof.
move=> hT hC hB hI.
pose L := @HomMap R Y Z T (introT (asboolP _) hT).
have hL : norm_bounded_linear NY NZ L by exists C.
have [hLp _] := @total_lone_bounded_linear_image R X Y Z NY NZ hNY hNZ hSepZ
  mu hm L C hC hB _ hI.1.
exact: (total_vector_integral_linear_image hL hLp hI).
Qed.

Section ConvolutionLaws.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variables U V W : lmodType R.
Variable NW : W -> R.
Hypothesis hNW : is_real_norm NW.
Variable B : U -> V -> W.
Local Notation conv f K g := (is_bilinear_kernel_convolution hNW B f K g).

(** Source for [convolution_kernel_agreement]: Federer 5.2.7, p. 542:
    the origin is a Lebesgue null set, so kernels that agree on
    R^m ~ {0} have the same convolution with f. *)
Lemma convolution_kernel_agreement (f : X -> U) (K1 K2 : X -> V)
    (g : X -> W) :
  (0 < m)%N -> (forall w, w != 0 -> K1 w = K2 w) -> conv f K1 g ->
  conv f K2 g.
Proof.
move=> hm hK hc x.
apply: (measure_vector_integral_almost_equal
  (euclidean_lebesgue_is_measure R m) (hc x)).
rewrite /measure_almost_equal /measure_almost_everywhere.
rewrite partial_function_total_agreement.
have h0 : mu [set 0 : X] = 0 by exact: euclidean_lebesgue_origin_null hm.
apply: (measure_null_subset (euclidean_lebesgue_is_measure R m) _ h0).
move=> w hw; apply: contrapT=> hw0; apply: hw.
by rewrite /= hK //; apply/eqP.
Qed.

Hypothesis hB : TensorUP.bilinear B.

(** Source for [convolution_kernel_sum]: Federer 5.2.7, p. 542, and
    2.4.12, p. 87: f * (sum_i K_i) = sum_i f * K_i. *)
Lemma convolution_kernel_sum (I : eqType) (r : seq I) (f : X -> U)
    (K : I -> X -> V) (g : I -> X -> W) :
  (forall i, i \in r -> conv f (K i) (g i)) ->
  conv f (fun w => \sum_(i <- r) K i w) (fun x => \sum_(i <- r) g i x).
Proof.
move=> hc x; elim: r hc=> [|i r IH] hc.
  have hZ : (fun w => (B (f (x - w)) (\sum_(i <- [::]) K i w)
      : real_norm_metric_space hNW)) = (fun _ => 0).
    by apply: funext=> w; rewrite big_nil (bil0r hB).
  rewrite /= hZ big_nil.
  exact: (measure_vector_integral_zero hNW (euclidean_lebesgue_is_measure R m)).
have hE : (fun w => (B (f (x - w)) (\sum_(j <- i :: r) K j w)
    : real_norm_metric_space hNW)) =
  (fun w => (B (f (x - w)) (K i w) + B (f (x - w)) (\sum_(j <- r) K j w)
    : real_norm_metric_space hNW)).
  by apply: funext=> w; rewrite big_cons (bilDr hB).
rewrite /= hE big_cons.
apply: (total_vector_integral_add (euclidean_lebesgue_is_measure R m)).
  exact: hc i (mem_head _ _) x.
by apply: IH=> j hj; apply: hc; rewrite in_cons hj orbT.
Qed.
End ConvolutionLaws.

Section SymbolLaws.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NY := (inner_norm hY).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation v := (@coordinate_basis R k).
Variable A : S_m H R^o 2.
Local Notation core := (elliptic_symbol_core A).

(** Source for [elliptic_symbol_core_zero]: Federer 5.2.11, p. 547:
    S(0) = 0. *)
Lemma elliptic_symbol_core_zero : core (fun _ _ => 0) = 0.
Proof.
have h := elliptic_symbol_core_linear A (-1) (fun _ _ => 0) (fun _ _ => 0).
have hE : (fun i i' : 'I_m => (-1) *: (0 : Y) + 0) = (fun _ _ => 0).
  by apply: funext=> i; apply: funext=> i'; rewrite scaler0 addr0.
by rewrite hE scaleN1r addNr in h.
Qed.

(** Source for [elliptic_symbol_core_sum]: Federer 5.2.11, p. 547:
    S(sum_l phi_l) = sum_l S(phi_l). *)
Lemma elliptic_symbol_core_sum (I : Type) (r : seq I)
    (p : I -> 'I_m -> 'I_m -> Y) :
  core (fun i i' => \sum_(l <- r) p l i i') = \sum_(l <- r) core (p l).
Proof.
elim: r=> [|l r IH].
  rewrite big_nil; apply: (etrans _ elliptic_symbol_core_zero); congr core.
  by apply: funext=> i; apply: funext=> i'; rewrite big_nil.
have h := elliptic_symbol_core_linear A 1 (p l)
  (fun i i' => \sum_(l <- r) p l i i').
rewrite scale1r IH in h; rewrite big_cons -h; congr core.
by apply: funext=> i; apply: funext=> i'; rewrite big_cons scale1r.
Qed.

(** Source for [coordinate_functional_linear]: Federer 5.2.11, p. 547:
    the summands y |-> (a (y . v_j)) v_l of the coordinate formula of S
    are linear. *)
Lemma coordinate_functional_linear (a : R) (i l' : 'I_k) :
  linear (fun y : Y => (a * dotY y (v i)) *: v l').
Proof.
move=> b y z; rewrite (bilDl (inner_bilinear hY)) (bilZl (inner_bilinear hY)).
by rewrite scalerA -scalerDl; congr (_ *: _); rewrite scalar_scaleE; ring.
Qed.

(** Source for [coordinate_functional_bound]: Federer 1.7.1, p. 28
    (Cauchy's inequality): |(a (y . v_j)) v_l| <= |a| |y|. *)
Lemma coordinate_functional_bound (a : R) (i l' : 'I_k) (y : Y) :
  NY ((a * dotY y (v i)) *: v l') <= `|a| * NY y.
Proof.
rewrite inner_normZ euclidean_coordinate_unit_norm mulr1 normrM.
apply: ler_wpM2l=> //.
have h := inner_cauchy hY y (v i).
by rewrite euclidean_coordinate_unit_norm mulr1 in h.
Qed.

(** Source for [elliptic_symbol_core_integral]: Federer 2.4.12,
    pp. 87-88, and 5.2.11, p. 547: S commutes with the integral,
      int S(phi(w)) dmu w = S(int phi dmu). *)
Lemma elliptic_symbol_core_integral (T : choiceType) (mu : set T -> \bar R)
    (hmu : is_measure mu) (p : 'I_m -> 'I_m -> T -> Y)
    (y : 'I_m -> 'I_m -> Y) :
  (forall i i', is_measure_vector_integral mu
    (partial_function_total (fun w => (p i i' w : real_norm_metric_space hNY)))
    (y i i')) ->
  is_measure_vector_integral mu
    (partial_function_total (fun w =>
      (core (fun i i' => p i i' w) : real_norm_metric_space hNY))) (core y).
Proof.
move=> hp.
have hSep := @finite_norm_metric_separable R Y NY hNY k (@coordinate_basis R k)
  (@coordinate_basisP R k).
rewrite /elliptic_symbol_core.
apply: (total_vector_integral_sequence_sum hmu)=> i.
apply: (total_vector_integral_sequence_sum hmu)=> i0.
apply: (total_vector_integral_sequence_sum hmu)=> i'.
apply: (total_vector_integral_sequence_sum hmu)=> l'.
exact: (vector_integral_linear_map hSep hmu (coordinate_functional_linear _ _ _)
  (normr_ge0 _) (coordinate_functional_bound _ _ _) (hp i i')).
Qed.
End SymbolLaws.
