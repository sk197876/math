(** Federer (1969), 5.2.11, pp. 548-549: the derivatives of chi * H_v in
    the proof of L(chi * E) = chi, for one coordinate. Here chi : R^m -> R
    is the coordinate chi . v_l of the input, H_v = elliptic_kernel A
    (odd m) v with v = v_l, and the convolution
      G(x) = (chi * H_v)(x) = int chi(x - w) H_v(w) dL^m w
    is that of 5.2.7, p. 542, with the pairing (a, y) |-> a y. With
    j = (m+1)/2 (m odd), j = m/2 (m even) and n = 2j + 2 = m + 3,
    respectively m + 2:
    - G is of class n (5.2.8, p. 544, closing remark), since H_v is
      essentially homogeneous of degree 3, respectively 2;
    - for every sequence s of coordinate directions of length less than n,
      D_s G = chi * D_s H_v, of class n - |s| (5.2.7, p. 542, and 5.2.8);
    - the derivatives of order n exist and are symmetric (3.1.11);
    - Gamma = sum_(w in Lap^j words) D_w G = chi * Lap^j H_v is of class 2
      and D_(e_i, e_i') Gamma(x) = sum_w D_(i, i', w) G(x);
    - with Lambda = S(D^2 G) = L G, D_w Lambda(x) = S(D_(w, i, i') G(x));
    - G exists, and Lambda = chi * (k v) = (chi * k) v, with
      k(x) = int_{O*(m,1)} G''[xi(x)] dH^(m-1) xi (p. 548);
    - John's formula (5.2.10, p. 546) gives Lap^j(chi * k) = c(m) chi;
    - hence L Gamma = L Lap^j G = Lap^j L G = c(m) chi v
      (elliptic_convolution_operator_value), by the symmetry of the
      derivatives of order n of G. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  InnerProductUP InnerNormInequalities EuclideanInnerProduct
  CoordinateProjection InnerNorm InnerMetric HilbertFormCompactness
  FiniteCoordinates LinearBasis RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormRegularity NormRegularityOperations NormOpenDomainLaws
  NormBoundedBilinearUP NormIteratedDirectionalUP NormIteratedDirectionalLaws
  CompleteMetricUP VectorDaniellHypotheses EuclideanLebesgueDimensions
  MeasureUP PartialFunctionUP PartialFunctionBasic MeasurableFunctionUP
  MeasureVectorIntegralUP FiniteNormMetricPolish EuclideanCoordinateMetric
  LocalUniquenessExample ScalarNormMetricCompleteness RealPower
  EssentialHomogeneityUP EssentialKernelConvolutionUP
  EssentialKernelIteratedDifferentiation EssentialKernelHolderClass
  SphereIntegralOpenClass SymmetricForms EllipticSystemForms
  EllipticSymbolOperator EllipticSymbolProfile EllipticSymbolInverse
  EllipticKernelProfile EllipticKernelH LaplacianOperator CoordinatePartials
  EllipticElementarySolution EllipticSolutionLaws IteratedDirectionalAlgebra
  EllipticConvolutionTools EllipticKernelTrace LaplacianProjectionDual
  LaplacianConvolutionStep LaplacianJohnFormulae
  EssentialKernelConvolutionExistence EssentialKernelLocalIntegral
  MeasureIntegralUP MeasureSubsetIntegral RealExponentialSealed
  EuclideanHomInnerCharts EuclideanOrthogonalInvariantMeasures
  HausdorffMeasure ProjectionBeta LaplacianConvolutionCritical
  SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [scalar_vector_pairing_bilinear]: Federer 5.2.7, p. 542,
    the pairing (a, y) |-> a y of a real input with a vector kernel. *)
Lemma scalar_vector_pairing_bilinear (R : realType) (Y : lmodType R) :
  TensorUP.bilinear (fun (a : R^o) (y : Y) => a *: y).
Proof.
split=> [y b a a'|a b y z] /=.
  by change ((b * a + a') *: y = b *: (a *: y) + a' *: y);
    rewrite scalerDl scalerA.
by rewrite scalerDr !scalerA mulrC.
Qed.

Section CoordinateDerivatives.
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
Variable A : S_m H R^o 2.
Variable c : R.
Hypothesis hc : is_strong_ellipticity_bound A c.
Variable l : 'I_k.
Local Notation v := (vb l).
Local Notation K := (elliptic_kernel A (odd m) v).
Local Notation lambda := (elliptic_kernel_exponent R (odd m)).
Local Notation j := (elliptic_solution_order m).
Local Notation n := (j.*2.+2).
Local Notation W := (laplacian_words m j).
Local Notation P s := (coordinate_partials NY K s).
Local Notation B0 := (fun (a : R^o) (y : Y) => a *: y).
Local Notation conv f K g := (is_bilinear_kernel_convolution hNY B0 f K g).
Local Notation D F s x y :=
  (has_norm_iterated_directional NY setT F [seq e i | i <- s] x y).
Local Notation core := (elliptic_symbol_core A).

Variables (f : X -> R^o) (r M beta delta : R).
Hypotheses (hr : 0 <= r) (hM : 0 <= M).
Hypothesis hBound : forall x, `|f x| <= M.
Hypothesis hOff : forall x, r < N x -> f x = 0.
Hypothesis hMeas : is_measure_measurable_function mu
  (partial_function_total (fun x => (f x : real_norm_metric_space hR))).
Hypotheses (hDelta : 0 < delta < 1) (hBeta : 0 <= beta).
Hypothesis hHol : forall x y,
  `|f x - f y| <= beta * real_power (N (x - y)) delta.
Variable G : X -> Y.
Hypothesis hG : conv f K G.

Let nonzero_point_interior (z : X) : z != 0 ->
  norm_domain_interior N punctured z.
Proof.
move=> hz; exists (N z); split; first by rewrite inner_norm_gt0.
move=> h hh; apply/negP=> /eqP hzh.
have hE : h = - z by rewrite -[RHS]addr0 -hzh addKr.
by move: hh; rewrite hE inner_normN ltxx.
Qed.

(** Source for [elliptic_convolution_order]: Federer 5.2.11, pp. 548-549:
    n = 2j + 2 = m + lambda, with lambda = 3 (m odd) and 2 (m even). *)
Lemma elliptic_convolution_order : (n%:R - m%:R : R) = lambda.
Proof.
have h := elliptic_solution_order_double m.
rewrite /elliptic_kernel_exponent -addn2 h.
case: (odd m).
  by rewrite -addn1 -addnA natrD addrAC subrr add0r.
by rewrite natrD addrAC subrr add0r.
Qed.

Let hB0 : norm_bounded_bilinear abs NY NY B0.
Proof.
split; first exact: scalar_vector_pairing_bilinear.
exists 1; split; first exact: ler01.
by move=> a y; rewrite mul1r inner_normZ.
Qed.

Let hPair (a : R^o) (y : Y) : NY (B0 a y) <= `|a| * NY y.
Proof. by rewrite inner_normZ. Qed.

Let hSepR := scalar_norm_separable R.
Let hCR := @scalar_norm_metric_complete R.
Let hSepY := @finite_norm_metric_separable R Y NY hNY k vb
  (@coordinate_basisP R k).
Let hCY := @finite_norm_metric_complete R Y NY hNY k vb
  (@coordinate_basisP R k).
Let hK := federer_5_2_11_kernel_class hc (odd m) v.
Let hKHom := federer_5_2_11_kernel_homogeneous hc (odd m) v.

(** Source for [elliptic_convolution_class]: Federer 5.2.8, p. 544,
    closing remark, used on p. 549: chi * H_v is of class n. *)
Lemma elliptic_convolution_class : norm_class hN hNY setT G n.
Proof.
have hHom : is_essentially_homogeneous_kernel N (n%:R - m%:R) K.
  by rewrite elliptic_convolution_order.
exact: (@essential_kernel_convolution_holder_class R m R^o Y Y abs NY NY hR
  hNY hNY B0 (@scalar_vector_pairing_bilinear R Y) hPair hSepR hSepY hSepY hCR
  hCY f K G n r beta delta hm (ltn0Sn _) hr hDelta hBeta hHol hOff hK hHom hG).
Qed.

(** Source for [elliptic_convolution_word]: Federer 5.2.7, p. 542, and
    5.2.8, p. 544: for |s| < n, D_s(chi * H_v) = chi * D_s H_v, of class
    n - |s|. *)
Lemma elliptic_convolution_word (s : seq 'I_m) : (size s < n)%N ->
  exists q : X -> Y, (forall x, D G s x (q x)) /\ conv f (P s) q /\
    norm_class hN hNY setT q (n - size s).
Proof.
move=> hs.
have hsz : ((size [seq e i | i <- s])%:R : R) < m%:R + lambda.
  rewrite size_map -elliptic_convolution_order addrCA subrr addr0 ltr_nat.
  exact: hs.
have [theta [q [hTh [hThHom [hQ [hIterTh hIterQ]]]]]] :=
  @essential_kernel_iterated_kernel R m R^o Y Y abs NY NY hR hNY hNY B0 hB0 hm
    hSepR hSepY hSepY hCY r f M hr hM hBound hOff hMeas
    [seq e i | i <- s] lambda K G hsz hK hKHom hG.
exists q; split; first exact: hIterQ.
have hThP w : w != 0 -> theta w = P s w.
  move=> hw; have := coordinate_partials_directional (hNY := hNY)
    nonzero_point_interior s hK hw.
  exact: (norm_iterated_directional_unique hNY (hIterTh w hw)).
split; first exact: (convolution_kernel_agreement hm hThP hQ).
have hHom : is_essentially_homogeneous_kernel N
    ((n - size s)%:R - m%:R) theta.
  rewrite natrB ?(ltnW hs) // addrAC elliptic_convolution_order.
  by rewrite size_map in hThHom.
have hp : (0 < n - size s)%N by rewrite subn_gt0.
exact: (@essential_kernel_convolution_holder_class R m R^o Y Y abs NY NY hR
  hNY hNY B0 (@scalar_vector_pairing_bilinear R Y) hPair hSepR hSepY hSepY hCR
  hCY f theta q (n - size s) r beta delta hm hp hr hDelta hBeta hHol hOff hTh
  hHom hQ).
Qed.

Let word_property (s : seq 'I_m) (q : X -> Y) :=
  (forall x, D G s x (q x)) /\ conv f (P s) q /\
    norm_class hN hNY setT q (n - size s).

(** Source for [elliptic_convolution_partial]: the choice of
    D_s(chi * H_v) for |s| < n, Federer 5.2.7, p. 542. *)
Definition elliptic_convolution_partial (s : seq 'I_m) : X -> Y :=
  if pselect (exists q, word_property s q) is left h then projT1 (cid h)
  else fun _ => 0.

Local Notation Q := elliptic_convolution_partial.

Lemma elliptic_convolution_partialP (s : seq 'I_m) : (size s < n)%N ->
  word_property s (Q s).
Proof.
move=> hs; rewrite /Q; case: pselect=> [h|hn]; first exact: projT2 (cid h).
by exfalso; apply: hn; exact: elliptic_convolution_word hs.
Qed.

(** Source for [elliptic_convolution_top_exists]: Federer 3.1.11,
    p. 223, and 5.2.8, p. 544: the derivatives of order n of chi * H_v
    exist, D_(i, s) G = D_i (chi * D_s H_v) with chi * D_s H_v of
    class 1. *)
Lemma elliptic_convolution_top_exists (s : seq 'I_m) (x : X) :
  size s = n -> exists y, D G s x y.
Proof.
case: s=> [//|i s] /= [hs].
have hlt : (size s < n)%N by rewrite hs.
have [hIt [_ hC]] := elliptic_convolution_partialP hlt.
rewrite hs subSnn in hC.
have [Dq hDq] := (norm_class_firstP hN hNY setT (Q s)).1 hC.
exists (Dq x (e i)).
apply: (kernel_iterated_direction_step hN hNY (F := Q s) (D := Dq)
  (s := [seq e i | i <- s]) (e i))=> //.
by move=> z hz; exact: (norm_class_one_differential hDq hz).
Qed.

(** Source for [elliptic_convolution_top]: the value D_s G(x) for
    |s| = n, Federer 3.1.11, p. 223. *)
Definition elliptic_convolution_top (s : seq 'I_m) : X -> Y :=
  projT1 (cid (norm_iterated_directional_representative_exists hNY setT G
    [seq e i | i <- s])).

Local Notation Z := elliptic_convolution_top.

Lemma elliptic_convolution_topP (s : seq 'I_m) (x : X) :
  size s = n -> D G s x (Z s x).
Proof.
move=> hs; have [y hy] := elliptic_convolution_top_exists x hs.
rewrite /Z; case: cid=> g hg /=.
by rewrite (hg _ _ hy).
Qed.

(** Source for [elliptic_convolution_top_symmetric]: Federer 3.1.11,
    p. 220: the derivatives of order n of the class-n map chi * H_v are
    symmetric. *)
Lemma elliptic_convolution_top_symmetric (s t : seq 'I_m) (x : X) :
  size s = n -> perm_eq s t -> Z s x = Z t x.
Proof.
move=> hs hst.
have ht : size t = n by rewrite -(perm_size hst).
apply: (iterated_directional_symmetric (k := n) elliptic_convolution_class
  _ _ (elliptic_convolution_topP x hs) (elliptic_convolution_topP x ht)).
  by rewrite size_map.
exact: perm_map.
Qed.

Let word_size (w : seq 'I_m) : w \in W -> size w = j.*2.
Proof. exact: laplacian_words_size. Qed.

(** Source for [elliptic_convolution_laplacian]: Federer 5.2.11, p. 549,
    Lap^j(chi * H_v) = sum_w D_w(chi * H_v) = chi * Lap^j H_v. *)
Definition elliptic_convolution_laplacian (x : X) : Y :=
  \sum_(w <- W) Q w x.

Local Notation Gamma := elliptic_convolution_laplacian.

(** Source for [elliptic_convolution_laplacian_conv]: Federer 5.2.7,
    p. 542: Gamma = chi * (sum_w D_w H_v). *)
Lemma elliptic_convolution_laplacian_conv :
  conv f (fun z => \sum_(w <- W) P w z) Gamma.
Proof.
apply: (convolution_kernel_sum (@scalar_vector_pairing_bilinear R Y))=> w hw.
have hs : (size w < n)%N by rewrite word_size.
by have [_ [hC _]] := elliptic_convolution_partialP hs.
Qed.

(** Source for [elliptic_convolution_laplacian_class]: Federer 5.2.8,
    p. 544: Gamma is of class 2. *)
Lemma elliptic_convolution_laplacian_class :
  norm_class hN hNY setT Gamma 2.
Proof.
rewrite /Gamma; elim: W (@word_size)=> [|w ws IH] hW.
  have := @norm_class_constant R X Y N NY hN hNY setT 0 2
    (fun x _ => norm_full_domain_interior N x).
  by congr (norm_class _ _ _ _ _); apply: funext=> x; rewrite big_nil.
have hw : size w = j.*2 by apply: hW; rewrite mem_head.
have hs : (size w < n)%N by rewrite hw.
have [_ [_ hC]] := elliptic_convolution_partialP hs.
rewrite hw -addn2 addKn in hC.
have hws : forall w', w' \in ws -> size w' = j.*2.
  by move=> w' hw'; apply: hW; rewrite in_cons hw' orbT.
have := norm_class_add hC (IH hws).
by congr (norm_class _ _ _ _ _); apply: funext=> x; rewrite big_cons.
Qed.

(** Source for [elliptic_convolution_laplacian_second]: Federer 3.1.11,
    p. 223: D_(e_i, e_i') Gamma(x) = sum_w D_(i, i', w) G(x). *)
Lemma elliptic_convolution_laplacian_second (i i' : 'I_m) (x : X) :
  D Gamma [:: i; i'] x (\sum_(w <- W) Z [:: i, i' & w] x).
Proof.
apply: (iterated_directional_sum hNY)=> w hw.
have hs : (size w < n)%N by rewrite word_size.
have [hIt _] := elliptic_convolution_partialP hs.
apply: (iterated_directional_uncat hNY hIt).
have hsz : size [:: i, i' & w] = n by rewrite /= word_size.
exact: (elliptic_convolution_topP x hsz).
Qed.

(** Source for [elliptic_convolution_operator]: Federer 5.2.11, p. 547:
    Lambda = L(chi * H_v) = S(D^2(chi * H_v)). *)
Definition elliptic_convolution_operator (x : X) : Y :=
  core (fun i i' => Q [:: i; i'] x).

Local Notation Lambda := elliptic_convolution_operator.

Let two_lt_n : (2 < n)%N.
Proof. by rewrite !ltnS elliptic_solution_order_double; case: (odd m). Qed.

(** Source for [elliptic_convolution_operator_partials]: Federer 3.1.11,
    p. 223, used on p. 549: for w in the words of Lap^j,
    D_w Lambda(x) = S(D_(w, i, i') G(x)). *)
Lemma elliptic_convolution_operator_partials (w : seq 'I_m) (x : X) :
  w \in W -> D Lambda w x (core (fun i i' => Z (w ++ [:: i; i']) x)).
Proof.
move=> hw; rewrite /Lambda /elliptic_symbol_core.
apply: (iterated_directional_sum hNY)=> i _.
apply: (iterated_directional_sum hNY)=> i0 _.
apply: (iterated_directional_sum hNY)=> i' _.
apply: (iterated_directional_sum hNY)=> l' _.
apply: (iterated_directional_linear_image hNY hNY
  (coordinate_functional_linear (elliptic_coefficient A i i0 i' l') i0 l')
  (normr_ge0 _) (coordinate_functional_bound _ _ _)).
have hs2 : (size [:: i; i'] < n)%N by exact: two_lt_n.
have [hIt _] := elliptic_convolution_partialP hs2.
apply: (iterated_directional_uncat hNY hIt).
have hsz : size (w ++ [:: i; i']) = n.
  by rewrite size_cat word_size // addn2.
by have := elliptic_convolution_topP x hsz; rewrite map_cat.
Qed.
(** Source for [elliptic_convolution_exists]: Federer 5.2.7, p. 542,
    and 5.2.11, p. 548: the convolution chi * H_v exists, H_v being
    continuous on R^m ~ {0} and essentially homogeneous of degree
    lambda > -m. *)
Lemma elliptic_convolution_exists : exists g : X -> Y, conv f K g.
Proof.
have hK0 : norm_class_zero N NY punctured K :=
  (norm_class_zeroP hN hNY punctured K).1 (hK 0%N).
have hlam : 0 < m%:R + lambda.
  have := ler0n R m; rewrite /elliptic_kernel_exponent.
  by case: (odd m)=> h; lra.
have hLoc := essential_kernel_compact_norm_integral hNY hm hlam hK0 hKHom.
exact: (bilinear_kernel_convolution_exists hB0 hM hBound hOff hSepR hSepY hSepY
  hCY hMeas hLoc).
Qed.

Local Notation kappa := (elliptic_kernel_scalar (odd m)).

(** Source for [elliptic_convolution_operator_conv]: Federer 5.2.11,
    p. 549: L(chi * H_v) = chi * L H_v = chi * (k v), since
    L H_v(w) = k(w) v for w <> 0 (p. 548). *)
Lemma elliptic_convolution_operator_conv :
  conv f (fun w => kappa w *: v) Lambda.
Proof.
have [_ [_ hOp]] := federer_5_2_11_kernel_operator_scalar hm hc (odd m) v.
have hAg w : w != 0 -> core (fun i i' => P [:: i; i'] w) = kappa w *: v.
  move=> hw; have [p [hp ->]] := hOp w hw; congr core.
  apply: funext=> i; apply: funext=> i'.
  have h := coordinate_partials_directional (hNY := hNY)
    nonzero_point_interior [:: i; i'] hK hw.
  exact: (norm_iterated_directional_unique hNY h (hp i i')).
apply: (convolution_kernel_agreement hm hAg)=> x.
have hp i i' : is_measure_vector_integral mu (partial_function_total
    (fun w => (f (x - w) *: P [:: i; i'] w : real_norm_metric_space hNY)))
    (Q [:: i; i'] x).
  have [_ [hC _]] := elliptic_convolution_partialP (s := [:: i; i'])
    two_lt_n.
  exact: hC x.
have h := elliptic_symbol_core_integral A (euclidean_lebesgue_is_measure R m)
  hp.
move: h; congr (is_measure_vector_integral _ (partial_function_total _) _).
by apply: funext=> w; rewrite elliptic_symbol_core_scale.
Qed.

(** Source for [elliptic_convolution_scalar]: the scalar function
    chi * k with L(chi * H_v) = (chi * k) v, Federer 5.2.11, p. 549. *)
Definition elliptic_convolution_scalar (x : X) : R^o := dotY (Lambda x) v.

Local Notation Phi := elliptic_convolution_scalar.

Let dot_linear : linear (fun y : Y => (dotY y v : R^o)).
Proof.
move=> a y z; rewrite (bilDl (inner_bilinear hY)) (bilZl (inner_bilinear hY)).
by rewrite scalar_scaleE.
Qed.

Let dot_bound (y : Y) : `|dotY y v| <= 1 * NY y.
Proof.
rewrite mul1r; have h := inner_cauchy hY y v.
by rewrite euclidean_coordinate_unit_norm mulr1 in h.
Qed.

Let mul_linear : linear (fun a : R^o => a *: v).
Proof. by move=> a b d; rewrite scalerDl scalerA. Qed.

Let mul_bound (a : R^o) : NY (a *: v) <= 1 * `|a|.
Proof. by rewrite inner_normZ euclidean_coordinate_unit_norm mulr1 mul1r. Qed.

Let scalar_integral (x : X) :
  is_measure_vector_integral mu (partial_function_total (fun w =>
    ((f (x - w) * kappa w : R^o) : real_norm_metric_space hR))) (Phi x).
Proof.
have h := vector_integral_linear_map hSepR (euclidean_lebesgue_is_measure R m)
  dot_linear ler01 dot_bound (elliptic_convolution_operator_conv x).
move: h; congr (is_measure_vector_integral _ (partial_function_total _) _).
apply: funext=> w /=; rewrite !(bilZl (inner_bilinear hY)).
by rewrite euclidean_inner_basis /coordinate_basis ffunE eqxx !scalar_scaleE
  mulr1.
Qed.

(** Source for [elliptic_convolution_scalar_conv]: Federer 5.2.11,
    p. 549: chi * H_v satisfies L(chi * H_v) = (chi * k) v, the scalar
    convolution chi * k being taken with the pairing of 5.2.10. *)
Lemma elliptic_convolution_scalar_conv :
  is_bilinear_kernel_convolution hR (fun (u : R^o) (a : R^o) => a *: u) f
    (fun w => (kappa w : R^o)) Phi.
Proof.
move=> x; have h := scalar_integral x.
move: h; congr (is_measure_vector_integral _ (partial_function_total _) _).
by apply: funext=> w /=; rewrite mulrC.
Qed.

Lemma elliptic_convolution_operator_scalar (x : X) : Lambda x = Phi x *: v.
Proof.
have h := vector_integral_linear_map hSepY (euclidean_lebesgue_is_measure R m)
  mul_linear ler01 mul_bound (scalar_integral x).
apply: (measure_vector_integral_unique (elliptic_convolution_operator_conv x)).
move: h; congr (is_measure_vector_integral _ (partial_function_total _) _).
by apply: funext=> w /=; rewrite scalerA.
Qed.

(** Source for [elliptic_convolution_john]: Federer 5.2.10, p. 546
    (John's formulae), used on p. 549: Lap^j(chi * k) = c chi, with c
    the constant of 5.2.11, p. 548. *)
Lemma elliptic_convolution_john :
  is_iterated_laplacian hR j setT Phi (fun x => john_constant R m *: f x).
Proof.
have hD : 0 < delta <= 1 by case/andP: hDelta=> h0 h1; rewrite h0 ltW.
have hConv := elliptic_convolution_scalar_conv.
rewrite /elliptic_solution_order; case: ifP=> hodd.
  pose k' (w : X) := @projection_beta R m 1 (odd_gt0 hodd) 1%:E *
    sphere_mass R m * N w.
  have hAg w : w != 0 -> kappa w = k' w.
    move=> hw; rewrite hodd (elliptic_kernel_scalar_odd hm hw).
    by rewrite /k' (bool_irrelevance hm (odd_gt0 hodd)).
  have hConv' := kernel_punctured_agreement hm hAg hConv.
  rewrite john_constant_odd.
  exact: (federer_5_2_10_john_odd hSepR hCR hodd hD hBeta hHol hOff
    (federer_5_2_10_projection_integral (odd_gt0 hodd)) hConv').
have hev : ~~ odd m by rewrite hodd.
have hk w : w != 0 -> is_measure_subset_integral
    (@hausdorff_measure R
      (inner_metric_space (@euclidean_hom_inner_productP R m 1)) (m - 1))
    (euclidean_orthogonal_projections R m 1)
    (real_total_integrand (fun xi : Hom X (R_n R 1) =>
      @RealExponential.logarithm R
        (inner_norm (@euclidean_inner_productP R 1) (xi w))))
    (kappa w)%:E.
  move=> hw; have h := elliptic_kernel_scalar_dual hm (odd m) hw.
  move: h; rewrite hodd; congr (is_measure_subset_integral _ _ _ _).
  congr real_total_integrand; apply: funext=> xi /=.
  by rewrite ger0_norm //; exact: inner_norm_nonnegative.
rewrite john_constant_even //.
exact: (federer_5_2_10_john_even hSepR hCR hm hev hD hBeta hHol hOff hk
  hConv).
Qed.

(** Source for [elliptic_convolution_operator_value]: Federer 5.2.11,
    p. 549: L Lap^j(chi * H_v) = Lap^j L(chi * H_v) = Lap^j(chi * k) v
    = c chi v, by the symmetry of the derivatives of order n of
    chi * H_v. *)
Lemma elliptic_convolution_operator_value :
  is_elliptic_operator_value A setT Gamma
    (fun x => (john_constant R m * f x) *: v).
Proof.
split; first exact: elliptic_convolution_laplacian_class.
move=> x _; exists (fun i i' => \sum_(w <- W) Z [:: i, i' & w] x).
split=> [i i'|]; first exact: elliptic_convolution_laplacian_second.
rewrite elliptic_symbol_core_sum.
pose V w := dotY (core (fun i i' => Z (w ++ [:: i; i']) x)) v.
have hV w : w \in W -> has_norm_iterated_directional (fun t : R^o => `|t|)
    setT Phi [seq e i | i <- w] x (V w).
  move=> hw; exact: (iterated_directional_linear_image hNY hR dot_linear ler01
    dot_bound (elliptic_convolution_operator_partials x hw)).
have hL : (fun y => Phi y *: v) = Lambda.
  by apply: funext=> y; rewrite elliptic_convolution_operator_scalar.
have hcore w : w \in W -> core (fun i i' => Z [:: i, i' & w] x) = V w *: v.
  move=> hw.
  have h1 := iterated_directional_linear_image hR hNY mul_linear ler01 mul_bound
    (hV w hw).
  rewrite /= hL in h1.
  have h2 := elliptic_convolution_operator_partials x hw.
  rewrite -(norm_iterated_directional_unique hNY h2 h1); congr core.
  apply: funext=> i; apply: funext=> i'.
  apply: elliptic_convolution_top_symmetric; first by rewrite /= word_size.
  by rewrite -[[:: i, i' & w]]/([:: i; i'] ++ w) perm_catC.
rewrite (eq_big_seq _ hcore) -scaler_suml.
by rewrite -(iterated_laplacian_words_value elliptic_convolution_john hV).
Qed.
End CoordinateDerivatives.
