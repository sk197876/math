(** Federer (1969), 5.2.3, p. 534: concentration of the
    cosine-sum kernels in the Fourier argument for the
    converse of the Legendre necessity. The integral of a
    reflected translate is unchanged (4.1.2, p. 347), the
    cosine sums are continuous, and at a point of the
    support the kernel field G differs from iota times the
    gradient by at most eps iota + c0 Psi. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import Hom Bilinear BilinearNegation GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner InnerProductUP InnerNorm InnerNormInequalities
  InnerMetric HilbertFormCompactness RealNormUP NormDifferentialUP
  NormClassOneUP
  NormRegularity
  NormRegularityOperations NormOpenDomainLaws CurrentMapDifferential
  EuclideanLebesgueDimensions EuclideanReflectionTranslation
  PartialFunctionPrecomposition MeasurePushforward InjectivePushforwardIntegral
  MeasureIntegralGraphEquivalence CovariantMeasureImage
  MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic
  LatticeL1ApproximationLaws EllipticGradientTestBound
  RealTrigonometryUP CircularTrigonometryUP CircularTrigonometrySealed
  EllipticSystemForms EllipticLegendreTrigonometry EllipticLegendreCosineSums
  EllipticLegendreFourierPairing EllipticLegendreKernelPairing.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Concentration.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm hH).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GR := (@scalar_absolute_value_norm R).
Local Notation NR := (fun t : R^o => `|t|).
Local Notation T := (inner_metric_space hX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation S := (@CircularTrigonometry.sine R).
Local Notation C := (@CircularTrigonometry.cosine R).

(** Source for [legendre_reflection_integral]: the integral
    of y |-> g(x-y) equals that of g, by the reflected
    translation of Lebesgue measure in Federer 4.1.2,
    p. 347. *)
Lemma legendre_reflection_integral (g : T -> R) (a : R) (x : X) :
  is_measure_integral mu (real_total_integrand g) a%:E ->
  is_measure_integral mu (real_total_integrand (fun y : T => g (x - y))) a%:E.
Proof.
move=> hg.
pose hm := euclidean_lebesgue_is_measure R m.
pose u := fun z : T => (x - z : T).
have hInj : injective u.
  exact: can_inj (@euclidean_reflection_translation_involutive R m x).
have hPush : measure_pushforward u mu = mu :=
  @euclidean_reflection_translation_measure R m x.
have hi := (@injective_pushforward_integral_iff R T T mu hm u
  (real_total_integrand g) hInj a%:E).2.
rewrite hPush in hi.
exact: (measure_integral_graph_equivalent
  (@precompose_total_integrand_graph R T T u g) (hi hg)).
Qed.

(** Source for [legendre_cosine_sum_class]: a cosine sum
    is continuous, Federer 3.1.11, p. 220, for the kernels
    behind 5.2.3, p. 534. *)
Lemma legendre_cosine_sum_class (s : seq (R * X)) :
  norm_class GX GR (fun _ => True) (legendre_cosine_sum s) 0%N.
Proof.
have hFull (x : X) (_ : True) : norm_domain_interior NX (fun _ => True) x :=
  @norm_full_domain_interior R X NX x.
have hC0 : norm_class GR GR (fun _ => True) C 0%N :=
  @norm_class_lower R R^o R^o NR NR GR GR (fun _ => True) C 1 0 isT
    (@circular_cosine_class_one R).
elim: s=> [|q s IH].
  have -> : legendre_cosine_sum [::] = (fun _ : X => (0 : R^o)).
    by apply: funext=> t; rewrite /legendre_cosine_sum big_nil.
  exact: (@norm_class_constant R X R^o NX NR GX GR (fun _ => True) 0 0 hFull).
have -> : legendre_cosine_sum (q :: s) =
    (fun t : X => (q.1 *: (C (legendre_frequency_map q.2 t) : R^o)) +
      legendre_cosine_sum s t).
  by apply: funext=> t; rewrite /legendre_cosine_sum big_cons.
apply: (@norm_class_add R X R^o NX NR GX GR (fun _ => True)) IH.
apply: (@norm_class_scale R X R^o NX NR GX GR (fun _ => True)).
exact: (@norm_class_compose_on R X R^o R^o NX NR NR GX GR GR
  (fun _ => True) (fun _ => True) (legendre_frequency_map q.2) C 0
  (fun _ _ => Logic.I)
  (@norm_class_linear R X R^o NX NR GX GR (fun _ => True)
    (legendre_frequency_map q.2) 0 hFull (legendre_frequency_bounded q.2))
  hC0).
Qed.

Variable theta : X -> Y.
Local Notation D := (@current_map_differential R m k setT theta).
Local Notation r1 := (@euclidean_rank_one_hom R m k).
Variables sg ta : X -> Y.
Hypothesis hMom : forall w : X,
  legendre_hom_integral (fun x => C (B x w) *: D x) (r1 w (sg w)) /\
  legendre_hom_integral (fun x => S (B x w) *: D x) (- r1 w (ta w)).
Local Notation G := (legendre_kernel_field sg ta).
Local Notation ks := legendre_cosine_sum.

(** Source for [legendre_kernel_approximation]: at a point
    x whose translates of psi equal one on the support of the
    gradient, the kernel field differs from iota D theta(x) by
    at most eps iota + c0 Psi, where iota and Psi are the
    integrals of k psi and psi. This is the approximation of
    the identity in the Fourier argument behind Federer
    5.2.3, p. 534. *)
Lemma legendre_kernel_approximation (s : seq (R * X)) (psi : X -> R) (x : X)
    (iota Psi eps c0 : R) :
  is_measure_integral mu
    (real_total_integrand (fun t : T => ks s t * psi t)) iota%:E ->
  is_measure_integral mu (real_total_integrand (fun t : T => psi t)) Psi%:E ->
  (forall y, D y <> 0 -> psi (x - y) = 1) ->
  (forall t, 0 <= ks s t) -> (forall t, 0 <= psi t) -> 0 <= eps -> 0 <= c0 ->
  (forall y, ks s (x - y) * psi (x - y) * N (D y - D x) <=
    eps * (ks s (x - y) * psi (x - y)) + c0 * psi (x - y)) ->
  N (G s x - iota *: D x) <= eps * iota + c0 * Psi.
Proof.
move=> hk hPsi hOne hk0 hpsi0 he hc hBound.
pose hm := euclidean_lebesgue_is_measure R m.
have hQ := inner_bilinear hH.
pose P := G s x - iota *: D x.
have h1 := legendre_kernel_field_convolution hMom s x P.
have h1' : is_measure_integral mu (real_total_integrand
    (fun y : T => ks s (x - y) * psi (x - y) * Q (D y) P)) (Q (G s x) P)%:E.
  have -> : (fun y : T => ks s (x - y) * psi (x - y) * Q (D y) P) =
      (fun y : T => ks s (x - y) * Q (D y) P).
    apply: funext=> y; case: (pselect (D y = 0))=> [->|hy].
      by rewrite (bil0l hQ) !mulr0.
    by rewrite hOne // mulr1.
  exact: h1.
have h2 := legendre_reflection_integral x hk.
have h2' := real_total_integral_scale hm (Q (D x) P) h2.
have h3 := real_total_integral_subtract hm h1' h2'.
have hPP : Q (G s x) P - Q (D x) P * iota = Q P P.
  rewrite /P (bilDl hQ) (bilNl hQ) (bilZl hQ).
  change (Q (G s x) P - Q (D x) P * iota = Q (G s x) P + - (iota * Q (D x) P)).
  by rewrite mulrC.
rewrite hPP in h3.
have hPsi' := legendre_reflection_integral x hPsi.
have h4 := real_total_integral_add hm
  (real_total_integral_scale hm eps h2) (real_total_integral_scale hm c0 hPsi').
have h4' := real_total_integral_scale hm (N P) h4.
have hLe := elliptic_total_integral_le hm h3 h4'.
have hLe' : Q P P <= N P * (eps * iota + c0 * Psi).
  apply: hLe=> y.
  have hkp : 0 <= ks s (x - y) * psi (x - y) by rewrite mulr_ge0.
  have hcs := inner_cauchy_upper hH (D y - D x) P.
  have hEq : ks s (x - y) * psi (x - y) * Q (D y) P -
      Q (D x) P * (ks s (x - y) * psi (x - y)) =
      ks s (x - y) * psi (x - y) * Q (D y - D x) P.
    rewrite (bilDl hQ) (bilNl hQ); ring.
  rewrite hEq.
  apply: le_trans (ler_wpM2l hkp hcs) _.
  have hb := hBound y.
  have hNP := inner_norm_nonnegative hH P.
  have -> : ks s (x - y) * psi (x - y) * (N (D y - D x) * N P) =
      N P * (ks s (x - y) * psi (x - y) * N (D y - D x)) by ring.
  apply: (ler_wpM2l hNP); exact: hb.
have hNonneg : 0 <= eps * iota + c0 * Psi.
  have hz := real_total_zero_integral hm.
  have := elliptic_total_integral_le hm hz h4.
  apply=> y; apply: addr_ge0; apply: mulr_ge0=> //; exact: mulr_ge0.
rewrite -(inner_norm_sqr hH) in hLe'.
have hNP := inner_norm_nonnegative hH P.
case: (eqVneq (N P) 0)=> [->|hP0] //.
have hpos : 0 < N P by rewrite lt_def hP0 hNP.
by move: hLe'; rewrite expr2 ler_pM2l.
Qed.
End Concentration.
