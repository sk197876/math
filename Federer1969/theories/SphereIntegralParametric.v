(** Federer (1969), 5.2.9, p. 545: differentiation under the
    integral sign in
      int_{S^(m-1)} phi(w_1) T(<w, R(x)>) dH^(m-1) w.
    For a weight h summable over S^(m-1) and a map Psi of class
    infinity on the set of pairs (y, w) with y in an open set U of
    R^q and w <> 0, the Banach-valued integral (2.4.12, p. 87)
      F(y) = int_{S^(m-1)} h(w) Psi(y, w) dH^k w
    exists for y in U, F is of class infinity on U, and
      D_i F(y) = int_{S^(m-1)} h(w) D_(i) Psi(y, w) dH^k w.
    Uniform continuity of Psi and its partial derivatives on the
    compact sets {y} x S^(m-1) and the mean value inequality (3.1.1,
    p. 211) justify the passage to the limit. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology normedtype lra.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  InnerProductUP CoordinateProjection NormDifferentialUP GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct InnerNorm InnerMetric
  HilbertFormCompactness EuclideanCoordinateMetric NormClassOneUP
  NormClassZeroTopology NormRegularity NormPartialDerivative
  NormPartialDerivativeSegment CompleteMetricUP VectorDaniellHypotheses
  CompactNearbyUniformContinuity NormCompactFunctionBound
  NormDirectionalLimitation HausdorffMeasure MeasureUP MeasurableFunctionUP
  PartialFunctionUP PartialFunctionBasic MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic MeasureVectorIntegralUP
  TotalVectorIntegralArithmetic TotalVectorIntegralEstimate
  TotalVectorIntegralDomination MeasurableScalarVectorProduct
  KernelSphereVectorIntegral EuclideanBlockCoordinates SphereIntegralOpenClass
  SphereIntegralBlock.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [coordinate_basis_inner_norm]: the standard basis
    vectors of R^n have norm 1, Federer 1.7.1, p. 27. *)
Lemma coordinate_basis_inner_norm (R : realType) n (i : 'I_n) :
  inner_norm (@euclidean_inner_productP R n) (@coordinate_basis R n i) = 1.
Proof.
apply: (inner_norm_value _ ler01).
rewrite euclidean_inner_basis.
by rewrite /coordinate_basis ffunE eqxx expr1n.
Qed.

(** Source for [zmod_shift_identity]: an identity of additive
    groups used in the difference quotients of Federer 3.1.1,
    p. 211. *)
Lemma zmod_shift_identity (G : zmodType) (F A T Fa : G) :
  F - (A + T) - (Fa - A) = F - Fa - T.
Proof.
rewrite opprD !addrA opprB.
by rewrite [F - A - T]addrAC -[F - T - A + _]addrA addKr addrAC.
Qed.

(** Source for [partial_derivative_subtract_coordinate]: Federer
    3.1.1, p. 211. If D_i f(a) = v, then the partial derivative of
    z |-> f(z) - z_i c at a is v - c. *)
Lemma partial_derivative_subtract_coordinate (R : realType) n
    (Y : lmodType R) (NY : Y -> R) (f : R_n R n -> Y) (a : R_n R n)
    (i : 'I_n) (v c : Y) :
  has_norm_partial_derivative NY f a i v ->
  has_norm_partial_derivative NY (fun z => f z - z i *: c) a i (v - c).
Proof.
move=> hf e he; have [d [hd hb]] := hf e he.
exists d; split=> // t ht.
have ht0 : t != 0 by move: (andP ht).1; rewrite normr_gt0.
have hc : (a + t *: @coordinate_basis R n i) i = a i + t.
  by rewrite !ffunE eqxx; congr (_ + _); exact: mulr1.
have hEq : t^-1 *: (f (a + t *: @coordinate_basis R n i) -
    (a + t *: @coordinate_basis R n i) i *: c - (f a - a i *: c)) - (v - c) =
    t^-1 *: (f (a + t *: @coordinate_basis R n i) - f a) - v.
  rewrite hc scalerDl.
  have -> : f (a + t *: @coordinate_basis R n i) - (a i *: c + t *: c) -
      (f a - a i *: c) = (f (a + t *: @coordinate_basis R n i) - f a) -
      t *: c.
    exact: zmod_shift_identity.
  rewrite scalerBr scalerA mulVf // scale1r opprB addrA subrK.
  by [].
by rewrite hEq; exact: hb.
Qed.

Section Parametric.
Variable R : realType.
Variables q m k : nat.
Local Notation Y := (R_n R q).
Local Notation X := (R_n R m).
Local Notation Z := (R_n R (q + m)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R q)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R (q + m))).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R q)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation hNZ := (inner_norm_real_norm
  (@euclidean_inner_productP R (q + m))).
Local Notation M := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation H := (@hausdorff_measure R M k).
Local Notation hH := (@hausdorff_measure_is_measure R M k).
Local Notation S := ([set u : X | NX u = 1]).
Local Notation punctured := (fun w : X => is_true (w != 0)).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Local Notation Vm := (real_norm_metric_space hNV).
Hypothesis hVs : is_separable_normed_space hNV.
Hypothesis hVc : is_complete_metric_space Vm.
Variable h : X -> R.
Hypothesis hhM : is_measure_measurable_function H
  (partial_function_total (h : X -> real_line_metric R)).
Hypothesis hhS : summable_real_functions H (fun w => `|h w|).
Hypothesis hhOff : forall w, ~ S w -> h w = 0.
Variable U : Y -> Prop.
Hypothesis hU : forall y, U y -> norm_domain_interior NY U y.
Local Notation O := (@block_domain R q m U).

(** Source for [parametric_integrand]: the integrand
    w |-> h(w) Psi(y, w) of Federer 5.2.9, p. 545. *)
Definition parametric_integrand (Psi : Z -> V) (y : Y) (w : X) : V :=
  h w *: Psi (block_pair y w).

(** Source for [parametric_integral]: the Banach-valued integral
    F(y) = int h(w) Psi(y, w) dH^k w of Federer 2.4.12, p. 87, where
    it exists, and 0 elsewhere. *)
Definition parametric_integral (Psi : Z -> V) (y : Y) : V :=
  if pselect (exists v, is_measure_vector_integral H
    (partial_function_total (fun w => (parametric_integrand Psi y w : Vm))) v)
  is left e then projT1 (cid e) else 0.

(** Source for [sphere_compact]: S^(m-1) is compact, Federer
    2.5.10, p. 101. *)
Lemma sphere_compact : compact [set x : real_norm_metric_space hNX | S x].
Proof.
exact: (@finite_norm_unit_sphere_compact R X NX hNX m
  (@coordinate_basis R m) (@coordinate_basisP R m)).
Qed.

(** Source for [sphere_punctured]: S^(m-1) does not contain 0. *)
Lemma sphere_punctured : S `<=` punctured.
Proof.
move=> w hw; rewrite -(inner_norm_gt0 (@euclidean_inner_productP R m)).
by rewrite [NX w]hw ltr01.
Qed.

(** Source for [parametric_difference_bound]: Federer 2.4.12,
    pp. 87-88. If |f1(w) - f2(w)| <= e on S^(m-1), then
    |int h f1 - int h f2| <= e int |h|. *)
Lemma parametric_difference_bound (f1 f2 : X -> V) (v1 v2 : V) (e c : R) :
  0 <= e ->
  is_measure_integral H (real_total_integrand (fun w => `|h w|)) c%:E ->
  is_measure_vector_integral H
    (partial_function_total (fun w => (h w *: f1 w : Vm))) v1 ->
  is_measure_vector_integral H
    (partial_function_total (fun w => (h w *: f2 w : Vm))) v2 ->
  (forall w, S w -> NV (f1 w - f2 w) <= e) ->
  NV (v1 - v2) <= e * c.
Proof.
move=> he hc h1 h2 hb.
have hD := @total_vector_integral_subtract R X V NV hNV H hH _ _ v1 v2 h1 h2.
have hE := real_total_integral_scale hH e hc.
apply: (@total_vector_integral_dominated_norm R X V NV hNV H hH _ _ _ _ hD hE).
move=> w; rewrite -scalerBr (real_seminorm_scale hNV.1).
case: (pselect (S w))=> hw.
- by rewrite mulrC; apply: ler_wpM2r=> //; exact: hb.
- by rewrite hhOff // normr0 mul0r mulr0.
Qed.

(** Source for [parametric_integral_exists]: Federer 5.2.9, p. 545,
    and 2.4.12, p. 87. If Psi is continuous on the set of pairs (y, w)
    with y in U and w <> 0, then int h(w) Psi(y, w) dH^k w exists
    for y in U; it is dominated by sup_{S^(m-1)} |Psi(y, .)| |h|. *)
Lemma parametric_integral_exists (Psi : Z -> V) (y : Y) :
  norm_class_zero NZ NV O Psi -> U y ->
  is_measure_vector_integral H
    (partial_function_total (fun w => (parametric_integrand Psi y w : Vm)))
    (parametric_integral Psi y).
Proof.
move=> hPsi hy.
have hSec := block_section_class_zero hPsi hy.
have [B [hB hBound]] := @norm_class_zero_compact_bounded R X V NX NV hNX hNV
  punctured S _ sphere_compact sphere_punctured hSec.
have hMPsi := @kernel_sphere_punctured_measurable R m k V NV hNV _ hSec.
have hMeas := @measurable_scalar_vector_product R X V NV hNV H hH h
  (fun w => Psi (block_pair y w)) hVs hhM hMPsi.
have [c hc] := hhS.
have hBc := real_total_integral_scale hH B hc.
have hDom : forall w, NV (h w *: Psi (block_pair y w)) <= B * `|h w|.
  move=> w; rewrite (real_seminorm_scale hNV.1) mulrC.
  case: (pselect (S w))=> hw.
  - by apply: ler_wpM2r=> //; exact: hBound.
  - by rewrite hhOff // normr0 !mulr0.
have [v [hv _]] := @dominated_total_vector_integral_exists R X V NV hNV hVc
  H hH _ _ _ hVs hMeas hBc hDom.
rewrite /parametric_integral; case: pselect=> [e|ne].
- exact: (projT2 (cid e)).
- by case: ne; exists v.
Qed.

(** Source for [parametric_integral_class_zero]: Federer 5.2.9,
    p. 545. If Psi is continuous on the set of pairs (y, w) with y in
    U and w <> 0, then F is continuous on U. *)
Lemma parametric_integral_class_zero (Psi : Z -> V) :
  norm_class_zero NZ NV O Psi ->
  norm_class_zero NY NV U (parametric_integral Psi).
Proof.
move=> hPsi y0 hy0; split; first exact: hU.
move=> e he.
have [c hc] := hhS.
have hc1 : 0 < `|c| + 1 by rewrite ltr_wpDl.
pose e1 := e / (`|c| + 1).
have he1 : 0 < e1 by rewrite divr_gt0.
have hK := @block_section_compact R q m y0.
have hKO : (fun w : X => block_pair y0 w) @` S `<=` O.
  move=> z [w hw <-]; apply: block_pair_domain=> //.
  exact: sphere_punctured.
have [d [hd hUnif]] := @norm_class_zero_compact_uniform_nearby R Z V NZ NV hNZ
  hNV O _ Psi hK hKO hPsi e1 he1.
have [r [hr hBall]] := hU hy0.
exists (Num.min d r); split; first by rewrite lt_min hd hr.
move=> v hv; rewrite lt_min=> /andP [hvd hvr].
have hI1 := parametric_integral_exists hPsi hv.
have hI0 := parametric_integral_exists hPsi hy0.
have hB := parametric_difference_bound (ltW he1) hc hI1 hI0.
have hPoint : forall w, S w ->
    NV (Psi (block_pair (y0 + v) w) - Psi (block_pair y0 w)) <= e1.
  move=> w hw; apply: ltW; apply: hUnif.
  - by exists w.
  - apply: block_pair_domain=> //; exact: sphere_punctured.
  - by rewrite block_pair_sub addrAC subrr add0r subrr
      block_pair_first_zero_norm.
apply: le_lt_trans (hB hPoint) _.
apply: le_lt_trans (ler_wpM2l (ltW he1) (ler_norm c)) _.
rewrite /e1 -mulrA gtr_pMr // mulrC ltr_pdivrMr // mul1r.
by rewrite ltrDl ltr01.
Qed.

(** Source for [parametric_integral_partial]: Federer 5.2.9,
    p. 545, differentiation under the integral sign. If Psi and
    its partial derivative D = D_(i) Psi with respect to the i-th
    coordinate of y are continuous on the set of pairs (y, w) with y
    in U and w <> 0, then
      D_i F(y) = int h(w) D(y, w) dH^k w      for y in U. *)
Lemma parametric_integral_partial (Psi D : Z -> V) (i : 'I_q) :
  norm_class_zero NZ NV O D -> norm_class_zero NZ NV O Psi ->
  (forall z, O z -> has_norm_partial_derivative NV Psi z (lshift m i) (D z)) ->
  forall y, U y -> has_norm_partial_derivative NV (parametric_integral Psi)
    y i (parametric_integral D y).
Proof.
move=> hD hPsi hPart y0 hy0 e he.
have [c hc] := hhS.
have hc1 : 0 < `|c| + 1 by rewrite ltr_wpDl.
pose e1 := e / (`|c| + 1).
have he1 : 0 < e1 by rewrite divr_gt0.
have hK := @block_section_compact R q m y0.
have hKO : (fun w : X => block_pair y0 w) @` S `<=` O.
  move=> z [w hw <-]; apply: block_pair_domain=> //.
  exact: sphere_punctured.
have [d [hd hUnif]] := @norm_class_zero_compact_uniform_nearby R Z V NZ NV hNZ
  hNV O _ D hK hKO hD e1 he1.
have [r [hr hBall]] := hU hy0.
exists (Num.min d r); split; first by rewrite lt_min hd hr.
move=> t /andP [ht0 ht]; move: ht; rewrite lt_min=> /andP [htd htr].
have htn : t != 0 by rewrite -normr_gt0.
pose eps := @coordinate_basis R q i.
pose epsZ := @coordinate_basis R (q + m) (lshift m i).
have hShiftU : forall s : R, `|s| <= `|t| -> U (y0 + s *: eps).
  move=> s hs; apply: hBall.
  rewrite (inner_normZ (@euclidean_inner_productP R q)).
  by rewrite coordinate_basis_inner_norm mulr1; exact: le_lt_trans hs htr.
have hyt : U (y0 + t *: eps) by apply: hShiftU.
have hPoint : forall w, S w ->
    NV (t^-1 *: (Psi (block_pair (y0 + t *: eps) w) -
      Psi (block_pair y0 w)) - D (block_pair y0 w)) <= e1.
  move=> w hw.
  have hw0 := sphere_punctured hw.
  pose x := block_pair y0 w.
  pose g := fun z : Z => Psi z - z (lshift m i) *: D x.
  have hSeg : forall s : R, 0 <= s -> s <= 1 -> exists v : V,
      has_norm_partial_derivative NV g (x + (s * t) *: epsZ) (lshift m i) v /\
      NV v <= e1.
    move=> s hs0 hs1.
    have hst : `|s * t| <= `|t|.
      by rewrite normrM ger0_norm // ler_piMl.
    have hp : x + (s * t) *: epsZ = block_pair (y0 + (s * t) *: eps) w.
      by rewrite block_pair_basis_shift.
    have hO : O (x + (s * t) *: epsZ).
      by rewrite hp; apply: block_pair_domain=> //; exact: hShiftU.
    exists (D (x + (s * t) *: epsZ) - D x); split.
      exact: partial_derivative_subtract_coordinate (hPart _ hO).
    apply: ltW; apply: hUnif=> //.
      by exists w.
    rewrite addrAC subrr add0r (inner_normZ (@euclidean_inner_productP R _)).
    rewrite coordinate_basis_inner_norm mulr1.
    exact: le_lt_trans hst htd.
  have hBnd := @norm_partial_derivative_segment_bound R (q + m) V NV hNV g x
    (lshift m i) t e1 (ltW he1) hSeg.
  have hgE : g (x + t *: epsZ) - g x = Psi (x + t *: epsZ) - Psi x - t *: D x.
    have hcoord : (x + t *: epsZ) (lshift m i) = x (lshift m i) + t.
      by rewrite /epsZ !ffunE eqxx; congr (_ + _); exact: mulr1.
    by rewrite /g hcoord scalerDl zmod_shift_identity.
  have hxt : x + t *: epsZ = block_pair (y0 + t *: eps) w.
    by rewrite block_pair_basis_shift.
  have hEq : t^-1 *: (Psi (block_pair (y0 + t *: eps) w) - Psi x) - D x =
      t^-1 *: (g (x + t *: epsZ) - g x).
    rewrite hgE -hxt [in RHS]scalerBr scalerA mulVf // scale1r.
    by [].
  rewrite hEq (real_seminorm_scale hNV.1) normfV.
  rewrite ler_pdivrMl ?normr_gt0 // mulrC.
  exact: hBnd.
have hI1 := parametric_integral_exists hPsi hyt.
have hI0 := parametric_integral_exists hPsi hy0.
have hID := parametric_integral_exists hD hy0.
have hSub := @total_vector_integral_subtract R X V NV hNV H hH _ _ _ _ hI1 hI0.
have hSc := @total_vector_integral_scale R X V NV hNV H hH _ _ t^-1 hSub.
have hFun : (fun w => t^-1 *: (parametric_integrand Psi (y0 + t *: eps) w -
      parametric_integrand Psi y0 w)) =
    (fun w => h w *: (t^-1 *: (Psi (block_pair (y0 + t *: eps) w) -
      Psi (block_pair y0 w)))).
  apply: funext=> w; rewrite /parametric_integrand -scalerBr !scalerA.
  by rewrite mulrC.
rewrite hFun in hSc.
have hB := parametric_difference_bound (ltW he1) hc hSc hID hPoint.
apply: le_lt_trans hB _.
apply: le_lt_trans (ler_wpM2l (ltW he1) (ler_norm c)) _.
rewrite /e1 -mulrA gtr_pMr // mulrC ltr_pdivrMr // mul1r.
by rewrite ltrDl ltr01.
Qed.

(** Source for [parametric_integral_class]: Federer 5.2.9,
    p. 545, and 3.1.11, p. 221. If Psi is of class infinity on the
    set of pairs (y, w) with y in U and w <> 0, then F is of class n
    on U for every n. *)
Lemma parametric_integral_class n : forall Psi : Z -> V,
  norm_class_all_orders hNZ hNV O Psi ->
  norm_class hNY hNV U (parametric_integral Psi) n.
Proof.
have hO := @block_domain_interior R q m U hU.
elim: n=> [|n ih] Psi hPsi.
  apply/norm_class_zeroP; apply: parametric_integral_class_zero.
  exact: (norm_class_continuous (hPsi 0%N)).
pose Di (i : 'I_q) := @coordinate_partial_value R (q + m) V NV Psi (lshift m i).
have hDi i := @open_class_partial_smooth R (q + m) V NV hNV O Psi
  (lshift m i) hPsi.
apply: (@open_class_successor_coordinate_fields R q V NV hNV U
  (parametric_integral Psi) (fun i => parametric_integral (Di i)) n hU).
- apply: parametric_integral_class_zero.
  exact: (norm_class_continuous (hPsi 0%N)).
- move=> a i ha.
  have [hS hP] := hDi i.
  apply: (parametric_integral_partial _ _ hP)=> //.
  + exact: (norm_class_continuous (hS 0%N)).
  + exact: (norm_class_continuous (hPsi 0%N)).
- move=> i; have [hS _] := hDi i; exact: ih.
Qed.

(** Source for [parametric_integral_smooth]: Federer 5.2.9,
    p. 545. If Psi is of class infinity on the set of pairs (y, w)
    with y in U and w <> 0, then
      F(y) = int_{S^(m-1)} h(w) Psi(y, w) dH^k w
    exists for y in U and F is of class infinity on U. *)
Theorem parametric_integral_smooth (Psi : Z -> V) :
  norm_class_all_orders hNZ hNV O Psi ->
  norm_class_all_orders hNY hNV U (parametric_integral Psi) /\
  forall y, U y -> is_measure_vector_integral H
    (partial_function_total (fun w => (h w *: Psi (block_pair y w) : Vm)))
    (parametric_integral Psi y).
Proof.
move=> hPsi; split; first by move=> n; exact: parametric_integral_class.
move=> y hy; exact: (parametric_integral_exists
  (norm_class_continuous (hPsi 0%N)) hy).
Qed.
End Parametric.
