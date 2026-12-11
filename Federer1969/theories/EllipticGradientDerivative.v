(** Federer (1969), 5.2.11, p. 549, and 5.2.7, p. 542: for chi with
    compact support satisfying a Hölder condition, chi * E is of class 1
    and
      D_i (chi * E) = chi * D_i E,
    where (chi * E)(x) = int E(w)(chi(x - w)) dL^m w and D_i E is the
    kernel [elliptic_gradient_kernel] with columns D_i [E(.)(v_l)]. The
    proof splits chi = sum_l chi_l v_l into its coordinates and applies
    the first differentiation of 5.2.7, p. 542, to the scalar functions
    chi_l and the columns E(.)(v_l), which are of class infinity on
    R^m ~ {0} and essentially homogeneous of degree 2 - m. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology normedtype lra.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  InnerProductUP EuclideanInnerProduct CoordinateProjection InnerNorm
  InnerMetric HilbertFormCompactness FiniteCoordinates LinearBasis RealNormUP
  NormMetric NormDifferentialUP NormClassOneUP NormRegularity
  NormPartialDerivative NormIteratedDirectionalUP SphereIntegralOpenClass
  NormBoundedBilinearUP InnerNormInequalities CompleteMetricUP
  NormRegularityOperations NormDifferentialLinear MeasureVectorIntegralZero
  TotalVectorIntegralArithmetic
  VectorDaniellHypotheses EuclideanLebesgueDimensions MeasureUP
  PartialFunctionUP PartialFunctionBasic MeasurableFunctionUP
  MeasureVectorIntegralUP TotalVectorIntegralFiniteSum
  FiniteNormMetricPolish EuclideanCoordinateMetric
  EuclideanCoordinateTopology LocalUniquenessExample
  ScalarNormMetricCompleteness RealPower EssentialHomogeneityUP
  EssentialKernelConvolutionUP EssentialKernelConvolutionExistence
  EssentialKernelLocalIntegral EssentialKernelFirstDifferentiation
  SymmetricForms EllipticSystemForms CoordinatePartials
  LaplacianConvolutionPower EllipticElementarySolution EllipticSolutionLaws
  EllipticConvolutionTools EllipticCoordinateDerivatives
  EuclideanCoordinateHom CurrentMapDifferential Federer5214Lemmas
  NormDifferentialArithmetic NormOpenDomainLaws GradientKernelConvolution
  EllipticGradientColumns EllipticSolutionEssential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section GradientDerivative.
Variable R : realType.
Variables m k : nat.
Hypothesis hm : (0 < m)%N.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation N := (inner_norm hX).
Local Notation hN := (inner_norm_real_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation e := (@coordinate_basis R m).
Local Notation vb := (@coordinate_basis R k).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation B0 := (fun (a : R^o) (y : Y) => a *: y).
Local Notation ev := (fun (y : Y) (T : Hom Y Y) => T y).
Local Notation D := (@current_map_differential R m k).
Local Notation YT := (real_norm_metric_space hNY).
Variable A : S_m H R^o 2.
Variable c : R.
Hypothesis hc : is_strong_ellipticity_bound A c.
Local Notation E := (elliptic_solution A).

Let hSepR := scalar_norm_separable R.
Let hSepY := @finite_norm_metric_separable R Y NY hNY k vb
  (@coordinate_basisP R k).
Let hCY := @finite_norm_metric_complete R Y NY hNY k vb
  (@coordinate_basisP R k).

Let hB0 : norm_bounded_bilinear abs NY NY B0.
Proof.
split; first exact: scalar_vector_pairing_bilinear.
exists 1; split; first exact: ler01.
by move=> a y; rewrite mul1r inner_normZ.
Qed.

Let dot_sub (y z : Y) (l : 'I_k) :
  dotY (y - z) (vb l) = dotY y (vb l) - dotY z (vb l).
Proof. by rewrite !euclidean_inner_basis !ffunE. Qed.

Let hInt (x : X) : norm_domain_interior N setT x :=
  norm_full_domain_interior N x.

Let degree_bound : 1 < m%:R + (2 - m%:R) :> R.
Proof. by rewrite addrCA subrr addr0; lra. Qed.

Let hom_sum_apply (I : Type) (s : seq I) (G : I -> H) (v : X) :
  (\sum_(i <- s) G i) v = \sum_(i <- s) G i v.
Proof.
elim: s=> [|a s IH]; first by rewrite !big_nil hom_zeroE.
by rewrite !big_cons hom_addE IH.
Qed.

Let hom_coordinate_sum (L : Hom Y Y) (y : Y) :
  L y = \sum_(l < k) y l *: L (vb l).
Proof.
rewrite -{1}(euclidean_coordinate_expansion y) linear_sum.
by apply: eq_bigr=> l _; rewrite linearZ.
Qed.

Let class_sum (I : Type) (s : seq I) (G : I -> X -> Y) :
  (forall p, norm_class hN hNY setT (G p) 1%N) ->
  norm_class hN hNY setT (fun x => \sum_(p <- s) G p x) 1%N.
Proof.
move=> hG; elim: s=> [|p s ih].
  have -> : (fun x : X => \sum_(p <- [::]) G p x) = (fun _ => 0).
    by apply: funext=> x; rewrite big_nil.
  by apply: norm_class_constant=> x _; exact: hInt.
have -> : (fun x => \sum_(q <- p :: s) G q x) =
    (fun x => G p x + \sum_(q <- s) G q x).
  by apply: funext=> x; rewrite big_cons.
exact: norm_class_add (hG p) ih.
Qed.

Let differential_sum (I : Type) (s : seq I) (G : I -> X -> Y)
    (L : I -> H) (x : X) :
  (forall p, has_norm_differential N NY setT (G p) x (L p)) ->
  has_norm_differential N NY setT (fun z => \sum_(p <- s) G p z) x
    (\sum_(p <- s) L p).
Proof.
move=> hG; elim: s=> [|p s ih].
  have -> : (fun z : X => \sum_(p <- [::]) G p z) = (fun _ => 0).
    by apply: funext=> z; rewrite big_nil.
  by rewrite big_nil; exact: (norm_differential_constant hN hNY 0 (hInt x)).
have -> : (fun z => \sum_(q <- p :: s) G q z) =
    (fun z => G p z + \sum_(q <- s) G q z).
  by apply: funext=> z; rewrite big_cons.
rewrite big_cons; exact: (norm_differential_add hNY (hG p) ih).
Qed.

(** Source for [elliptic_column_convolution_derivative]: Federer 5.2.7,
    p. 542, applied in 5.2.11, p. 549: for a bounded measurable scalar
    function chi_l with compact support, chi_l * E(.)(v_l) is of class 1
    and D_i (chi_l * E(.)(v_l)) = chi_l * D_i [E(.)(v_l)]. *)
Lemma elliptic_column_convolution_derivative (f : X -> R^o) (l : 'I_k)
    (r M : R) (g : X -> Y) :
  0 <= r -> 0 <= M -> (forall x, `|f x| <= M) ->
  (forall x, r < N x -> f x = 0) ->
  is_measure_measurable_function mu
    (partial_function_total (fun x => (f x : real_norm_metric_space hR))) ->
  is_bilinear_kernel_convolution hNY B0 f (fun w => E w (vb l)) g ->
  norm_class hN hNY setT g 1%N /\ forall i : 'I_m,
    is_bilinear_kernel_convolution hNY B0 f
      (elliptic_gradient_column A l [:: i]) (fun x => D setT g x (e i)).
Proof.
move=> hr hM hBound hOff hMeas hg.
have hK := elliptic_solution_smooth hc (vb l).
have hHom := federer_5_2_11_solution_essential hc (vb l) hm.
have [Dk [L [hDk [hL hConv]]]] :=
  @essential_kernel_convolution_first_differentiation R m R^o Y Y abs NY NY
    hR hNY hNY B0 f (fun w => E w (vb l)) g (2 - m%:R) r M hm degree_bound
    hr hM hB0 hBound hOff hSepR hSepY hSepY hCY hMeas hK hHom hg.
have hg1 : norm_class hN hNY setT g 1%N.
  exact: (norm_class_firstP hN hNY setT g).2 (ex_intro _ L hL).
split=> // i.
have hDL : (fun x => D setT g x (e i)) = (fun x => L x (e i)).
  apply: funext=> x.
  have hdx := norm_class_one_differential hL (Logic.I : setT x).
  by rewrite (current_map_differential_unique hdx).
rewrite hDL.
apply: (convolution_kernel_agreement hm _ (hConv (e i)))=> w hw.
have h1 := norm_differential_partial hN hNY (hDk w hw) i.
have h2 := (open_class_partial_smooth i hK).2 w hw.
by rewrite (norm_partial_derivative_unique hNY h1 h2).
Qed.

(** Source for [federer_5_2_11_gradient_convolution_derivative]:
    Federer 5.2.11, p. 549: if chi : R^m -> R^(n-m) satisfies a Hölder
    condition and has compact support, then chi * E is of class 1 and
    D_i (chi * E) = chi * D_i E. *)
Theorem federer_5_2_11_gradient_convolution_derivative (f : X -> Y)
    (i : 'I_m) (r beta delta : R) (u g : X -> Y) :
  0 < delta <= 1 -> 0 <= beta ->
  (forall x y, NY (f x - f y) <= beta * real_power (N (x - y)) delta) ->
  (forall x, r < N x -> f x = 0) ->
  is_bilinear_kernel_convolution hNY ev f E u ->
  is_bilinear_kernel_convolution hNY ev f (elliptic_gradient_kernel A i) g ->
  norm_class hN hNY setT u 1%N /\ forall x, D setT u x (e i) = g x.
Proof.
move=> hD hBeta hHol hOff hu hg.
pose fl (l : 'I_k) (x : X) : R^o := dotY (f x) (vb l).
have hHl l x y : `|fl l x - fl l y| <= beta * real_power (N (x - y)) delta.
  rewrite /fl -dot_sub; apply: le_trans (hHol x y).
  have h := inner_cauchy hY (f x - f y) (vb l).
  by rewrite euclidean_coordinate_unit_norm mulr1 in h.
have hOl l x : `|r| < N x -> fl l x = 0.
  move=> hx; rewrite /fl hOff; last exact: le_lt_trans (ler_norm r) hx.
  exact: (bil0l (inner_bilinear hY)).
have hlam : 0 < m%:R + (2 - m%:R) :> R by rewrite addrCA subrr addr0.
have hcol l : exists G : X -> Y,
    is_bilinear_kernel_convolution hNY B0 (fl l) (fun w => E w (vb l)) G /\
    norm_class hN hNY setT G 1%N /\
    is_bilinear_kernel_convolution hNY B0 (fl l)
      (elliptic_gradient_column A l [:: i]) (fun x => D setT G x (e i)).
  have [M [b' [d' [hM hBd hMs hd' [hb' hH']]]]] :=
    holder_reduction hR hD hBeta (hHl l) (hOl l).
  have hK0 : norm_class_zero N NY punctured (fun w => E w (vb l)) :=
    (norm_class_zeroP hN hNY punctured _).1
      (elliptic_solution_smooth hc (vb l) 0%N).
  have hLoc := essential_kernel_compact_norm_integral hNY hm hlam hK0
    (federer_5_2_11_solution_essential hc (vb l) hm).
  have [G hG] := bilinear_kernel_convolution_exists hB0 hM hBd (hOl l)
    hSepR hSepY hSepY hCY hMs hLoc.
  have [hG1 hGi] := elliptic_column_convolution_derivative (normr_ge0 r) hM
    hBd (hOl l) hMs hG.
  by exists G; split=> //; split=> //; exact: hGi i.
have [G hG] := choice hcol.
have huG : u = (fun x => \sum_(l < k) G l x).
  apply: funext=> x.
  have hs := total_vector_integral_sequence_sum
    (euclidean_lebesgue_is_measure R m) (index_enum 'I_k)
    (fun l => (hG l).1 x).
  apply: (measure_vector_integral_unique (hu x)); move: hs.
  congr (is_measure_vector_integral _ (partial_function_total _) _).
  apply: funext=> w.
  rewrite (hom_coordinate_sum (E w) (f (x - w))); apply: eq_bigr=> l _.
  by rewrite /fl euclidean_inner_basis.
have hu1 : norm_class hN hNY setT u 1%N.
  by rewrite huG; apply: class_sum=> l; exact: (hG l).2.1.
split=> // x.
have hDu : D setT u x = \sum_(l < k) D setT (G l) x.
  apply: current_map_differential_unique; rewrite huG.
  apply: differential_sum=> l.
  exact: elliptic_class_one_current_differential (hG l).2.1 Logic.I.
rewrite hDu hom_sum_apply.
have hs := total_vector_integral_sequence_sum
  (euclidean_lebesgue_is_measure R m) (index_enum 'I_k)
  (fun l => (hG l).2.2 x).
apply: (measure_vector_integral_unique hs); move: (hg x).
congr (is_measure_vector_integral _ (partial_function_total _) _).
apply: funext=> w.
rewrite /elliptic_gradient_kernel /gradient_kernel_hom coordinate_homE.
by apply: eq_bigr=> l _; rewrite /fl euclidean_inner_basis.
Qed.

End GradientDerivative.
