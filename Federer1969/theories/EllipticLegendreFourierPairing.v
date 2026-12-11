(** Federer (1969), 5.2.3, p. 534: integration by parts
    against the real Fourier modes x |-> cos(x.w), sin(x.w)
    for the converse of the Legendre necessity. For a test
    theta the cosine and sine moments of the gradient are the
    rank-one maps of the sine and cosine moments of theta.
    The vanishing derivative integral is that of 4.1.1,
    p. 346. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import Hom Bilinear BilinearNegation GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct CoordinateProjection
  EuclideanHomInnerCharts EuclideanRankOneInner InnerProductUP InnerNorm
  InnerMetric HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  NormDifferentialLinear NormDifferentialChain NormDifferentialDirectional
  NormDifferentialScalarProduct NormHigherCurveDerivativeUP NormClassOneUP
  NormRegularity NormRegularityOperations NormRegularityLinearMaps
  NormRegularityBilinear NormOpenDomainLaws NormFiniteLinearBound
  EuclideanScalarCoordinateMaps SmoothCompactSet CurrentMapDifferential
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic
  LatticeL1ApproximationLaws MeasureIntegralUniqueness
  NormCompactScalarSummability CompactScalarDirectionalIntegralZero
  RealTrigonometryUP CircularTrigonometryUP CircularTrigonometrySealed
  CircularScalarLipschitz EllipticSystemForms EllipticLegendreTrigonometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [legendre_frequency_map]: the covector
    x |-> x.w of the Fourier mode with frequency w,
    Federer 5.2.3, p. 534. *)
Definition legendre_frequency_map (R : realType) m (w : R_n R m) :
    Hom (R_n R m) R^o.
Proof.
apply: (@HomMap R (R_n R m) R^o (fun x => euclidean_inner_product x w)).
apply/asboolP=> c x y.
by rewrite (bilDl (inner_bilinear (@euclidean_inner_productP R m)))
  (bilZl (inner_bilinear (@euclidean_inner_productP R m))).
Defined.

Section HomIntegrals.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation T := (inner_metric_space hX).
Local Notation e := (@coordinate_basis R m).
Local Notation f := (@coordinate_basis R k).
Local Notation r1 := (@euclidean_rank_one_hom R m k).

(** Source for [legendre_integral_sum]: the integral of a
    finite sum is the sum of the integrals, Federer 2.4.4(4),
    p. 82, used in 5.2.3, p. 534. *)
Lemma legendre_integral_sum (I : Type) (r : seq I) (g : I -> T -> R)
    (a : I -> R) :
  (forall i, is_measure_integral mu (real_total_integrand (g i)) (a i)%:E) ->
  is_measure_integral mu
    (real_total_integrand (fun x : T => \sum_(i <- r) g i x))
    (\sum_(i <- r) a i)%:E.
Proof.
move=> hg; pose hm := euclidean_lebesgue_is_measure R m.
elim: r=> [|i r IH].
  rewrite big_nil.
  have -> : (fun x : T => \sum_(i <- [::]) g i x) = (fun _ => 0).
    by apply: funext=> x; rewrite big_nil.
  exact: real_total_zero_integral hm.
rewrite big_cons.
have -> : (fun x : T => \sum_(j <- i :: r) g j x) =
    (fun x => g i x + \sum_(j <- r) g j x).
  by apply: funext=> x; rewrite big_cons.
exact (real_total_integral_add hm (hg i) IH).
Qed.

Lemma legendre_hom_sum_apply (I : Type) (r : seq I) (F : I -> H) (x : X) :
  (\sum_(i <- r) F i) x = \sum_(i <- r) F i x.
Proof.
elim: r=> [|i r IH]; first by rewrite !big_nil hom_zeroE.
by rewrite !big_cons hom_addE IH.
Qed.

Lemma legendre_coordinate_synthesis n (y : R_n R n) :
  y = \sum_j y j *: @coordinate_basis R n j.
Proof.
apply/ffunP=> l; rewrite sum_ffunE (bigD1 l) //= big1.
  rewrite ffunE /coordinate_basis ffunE eqxx addr0.
  exact: (esym (mulr1 (y l))).
move=> j hj; rewrite ffunE /coordinate_basis ffunE eq_sym (negbTE hj).
exact: (mulr0 (y j)).
Qed.

(** Source for [legendre_hom_expansion]: a linear map on
    R^m with values in R^k is the sum of the rank-one maps
    of its coordinates, Federer 1.4.5, p. 21, used in 5.2.3,
    p. 534. *)
Lemma legendre_hom_expansion (L : H) :
  L = \sum_i \sum_j L (e i) j *: r1 (e i) (f j).
Proof.
apply: hom_ext=> x.
rewrite legendre_hom_sum_apply.
rewrite {1}(legendre_coordinate_synthesis x) linear_sum.
apply: eq_bigr=> i _; rewrite legendre_hom_sum_apply linearZ.
have hr j : r1 (e i) (f j) x = x i *: f j.
  by change (B x (e i) *: f j = x i *: f j); rewrite euclidean_inner_basis.
transitivity (x i *: \sum_j L (e i) j *: f j).
  by rewrite -legendre_coordinate_synthesis.
rewrite scaler_sumr; apply: eq_bigr=> j _.
by rewrite hom_scaleE hr !scalerA mulrC.
Qed.

(** Source for [legendre_hom_integral]: the coordinatewise
    integral of a field of linear maps, Federer 2.4.4,
    p. 82, used in 5.2.3, p. 534. *)
Definition legendre_hom_integral (F : X -> H) (Z : H) :=
  forall i j, is_measure_integral mu
    (real_total_integrand (fun x : T => F x (e i) j)) (Z (e i) j)%:E.

(** Source for [legendre_hom_integral_linear]: a linear
    functional commutes with the coordinatewise integral,
    Federer 2.4.4(3)-(4), p. 82, used in 5.2.3, p. 534. *)
Lemma legendre_hom_integral_linear (F : X -> H) (Z : H)
    (l : {linear H -> R^o}) :
  legendre_hom_integral F Z ->
  is_measure_integral mu
    (real_total_integrand (fun x : T => l (F x))) (l Z)%:E.
Proof.
move=> hF; pose hm := euclidean_lebesgue_is_measure R m.
have hE (L : H) : l L = \sum_i \sum_j L (e i) j * l (r1 (e i) (f j)).
  rewrite {1}(legendre_hom_expansion L) linear_sum.
  apply: eq_bigr=> i _; rewrite linear_sum.
  by apply: eq_bigr=> j _; rewrite linearZ.
have -> : (fun x : T => l (F x)) =
    (fun x : T => \sum_i \sum_j F x (e i) j * l (r1 (e i) (f j))).
  by apply: funext=> x; rewrite hE.
rewrite hE; apply: legendre_integral_sum=> i.
apply: legendre_integral_sum=> j.
have h := real_total_integral_scale hm (l (r1 (e i) (f j))) (hF i j).
have -> : (fun x : T => F x (e i) j * l (r1 (e i) (f j))) =
    (fun x : T => l (r1 (e i) (f j)) * F x (e i) j).
  by apply: funext=> x; rewrite mulrC.
by rewrite mulrC.
Qed.
End HomIntegrals.

Section FourierPairing.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation B := (@euclidean_inner_product R m).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GR := (@scalar_absolute_value_norm R).
Local Notation NR := (fun t : R^o => `|t|).
Local Notation T := (inner_metric_space hX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation S := (@CircularTrigonometry.sine R).
Local Notation C := (@CircularTrigonometry.cosine R).
Local Notation ht := (@CircularTrigonometry.laws R).
Local Notation hb := (circular_trig_basic ht).
Variable theta : X -> Y.
Hypothesis hTest : is_elliptic_system_test setT theta.
Local Notation D := (@current_map_differential R m k setT theta).

Lemma legendre_frequency_bounded (w : X) :
  norm_bounded_linear NX NR (legendre_frequency_map w).
Proof.
exact: (@norm_finite_linear_bounded R X R^o _ _ GX GR
  m (@coordinate_basis R m) (@coordinate_basisP R m)
  (legendre_frequency_map w)).
Qed.

(** Source for [legendre_test_compact_set]: the compact
    support of a test as a compact set for the norm topology
    of 4.1.1, p. 343, used in 5.2.3, p. 534. *)
Lemma legendre_test_compact_set :
  exists K : smooth_compact_set GX (fun _ => True),
    forall x, ~ smooth_compact_carrier K x -> theta x = 0.
Proof.
have [_ [K0 [hK0 [_ hOff]]]] := hTest.
have hKN := continuous_compact
  (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m)) hK0.
change (@compact (real_norm_metric_space GX) ((fun x : X => x) @` K0)) in hKN.
rewrite image_id in hKN.
by exists (@Build_smooth_compact_set R X NX GX (fun _ => True) K0
  (fun _ _ => Logic.I) hKN).
Qed.

(** Source for [legendre_fourier_scalar]: integration by
    parts of F(x.w) theta_j(x) in the direction v, by the
    vanishing derivative integral of 4.1.1, p. 346, for the
    Fourier argument behind 5.2.3, p. 534. *)
Lemma legendre_fourier_scalar (F F' : R -> R) (w v : X) (j : 'I_k) :
  norm_class GR GR (fun _ => True) F 1%N ->
  norm_class GR GR (fun _ => True) F' 0%N ->
  (forall a, has_norm_differential NR NR (fun _ => True) F a
    (@scalar_coefficient_linear_map R R^o (F' a))) ->
  exists s : R,
    is_measure_integral mu
      (real_total_integrand (fun x => F' (B x w) * theta x j)) s%:E /\
    is_measure_integral mu
      (real_total_integrand (fun x => F (B x w) * D x v j)) (- (B v w * s))%:E.
Proof.
move=> hF hF' hdF.
have [hT _] := hTest.
have [K hKOff] := legendre_test_compact_set.
pose hm := euclidean_lebesgue_is_measure R m.
have hFull (x : X) (_ : True) : norm_domain_interior NX (fun _ => True) x :=
  @norm_full_domain_interior R X NX x.
pose Lw := legendre_frequency_map w.
have hLw := legendre_frequency_bounded w.
pose Pj := @euclidean_scalar_coordinate_map R k j.
have hPj := @euclidean_scalar_coordinate_bounded R k j.
have hU (G : R -> R) n : norm_class GR GR (fun _ => True) G n ->
    norm_class GX GR (fun _ => True) (fun x => G (Lw x)) n.
  move=> hG.
  exact: (@norm_class_compose_on R X R^o R^o NX NR NR GX GR GR
    (fun _ => True) (fun _ => True) Lw G n (fun _ _ => Logic.I)
    (@norm_class_linear R X R^o NX NR GX GR (fun _ => True) Lw n hFull hLw) hG).
have hTj n : norm_class GX GR (fun _ => True) (fun x => Pj (theta x)) n :=
  @norm_class_postcompose_linear R X Y R^o NX NY NR GX GY GR setT theta Pj n
    hPj (hT n).
pose P x := F (Lw x) *: Pj (theta x).
have hP1 : norm_class GX GR (fun _ => True) P 1%N :=
  @norm_class_scalar_product R X R^o NX NR GX GR (fun _ => True)
    (fun x => F (Lw x)) (fun x => Pj (theta x)) 1%N (hU F 1%N hF) (hTj 1%N).
have [DP hDP] :=
  (@norm_class_firstP R X R^o NX NR GX GR (fun _ => True) P).1 hP1.
have hP0 x : ~ smooth_compact_carrier K x -> P x = 0.
  move=> hx; rewrite /P hKOff //.
  change (F (Lw x) * (0 : Y) j = 0); by rewrite ffunE mulr0.
have hzero := @compact_scalar_directional_integral_zero R X NX GX m
  (@coordinate_basis R m) (@coordinate_basisP R m) mu hm
  (@euclidean_distribution_measure_borel R m)
  (@euclidean_distribution_measure_compact_finite R m)
  (@euclidean_distribution_measure_translation R m) K P DP v hDP hP0.
have hDPv x : DP x v = B v w * F' (B x w) * theta x j + F (B x w) * D x v j.
  have hu : has_norm_differential NX NR (fun _ => True) (fun x => F (Lw x)) x
      (hom_comp (@scalar_coefficient_linear_map R R^o (F' (Lw x))) Lw).
    have hc := @norm_differential_chain R X R^o R^o NX NR NR GX GR GR
      (fun _ => True) (fun _ => True) Lw F x Lw
      (@scalar_coefficient_linear_map R R^o (F' (Lw x)))
      (@norm_differential_linear R X R^o NX NR GX GR (fun _ => True) x Lw
        (hFull x Logic.I) hLw) (hdF (Lw x)).
    have hDom : (fun x : X => True /\ True) = (fun _ => True).
      by apply: funext=> z; apply: propext; split.
    by rewrite hDom in hc.
  have hDx := @current_map_differential_actual R m k setT theta hT x Logic.I.
  have ht : has_norm_differential NX NR (fun _ => True)
      (fun x => Pj (theta x)) x
      (hom_comp Pj (D x)).
    have hc := @norm_differential_chain R X Y R^o NX NY NR GX GY GR
      setT (fun _ => True) theta Pj x (D x) Pj hDx
      (@norm_differential_linear R Y R^o NY NR GY GR (fun _ => True)
        (theta x) Pj
        (@norm_full_domain_interior R Y NY (theta x)) hPj).
    have hDom : (fun x : X => setT x /\ True) = (fun _ => True).
      by apply: funext=> z; apply: propext; split.
    by rewrite hDom in hc.
  have hp := @norm_differential_scalar_product R X R^o NX NR GX GR
    (fun _ => True) (fun x => F (Lw x)) (fun x => Pj (theta x)) x _ _ hu ht.
  have hE := norm_differential_unique GX GR
    (norm_class_one_differential hDP Logic.I) hp.
  rewrite hE /scalar_vector_product_linear_term.
  rewrite !hom_addE !hom_compE !hom_scaleE.
  change (B v w * F' (B x w) * theta x j + F (B x w) * D x v j =
    B v w * F' (B x w) * theta x j + F (B x w) * D x v j).
  by [].
have hQ0 : norm_class GX GR (fun _ => True)
    (fun x => F' (Lw x) *: Pj (theta x)) 0%N :=
  @norm_class_scalar_product R X R^o NX NR GX GR (fun _ => True)
    (fun x => F' (Lw x)) (fun x => Pj (theta x)) 0%N (hU F' 0%N hF') (hTj 0%N).
have hQOff x : ~ smooth_compact_carrier K x -> F' (B x w) * theta x j = 0.
  by move=> hx; rewrite hKOff // ffunE mulr0.
have [s hs] := @norm_compact_scalar_summable R X NX GX mu hm
  (@euclidean_distribution_measure_borel R m)
  (@euclidean_distribution_measure_compact_finite R m) K
  (fun x => F' (B x w) * theta x j)
  ((@norm_class_zeroP R X R^o NX NR GX GR (fun _ => True) _).1 hQ0) hQOff.
exists s; split=> //.
have hsc := real_total_integral_scale hm (B v w) hs.
have hd := real_total_integral_subtract hm hzero hsc.
have hEq : (fun x => DP x v - B v w * (F' (B x w) * theta x j)) =
    (fun x => F (B x w) * D x v j).
  apply: funext=> x; rewrite hDPv; ring.
by rewrite hEq sub0r in hd.
Qed.
Local Notation r1 := (@euclidean_rank_one_hom R m k).
Local Notation e := (@coordinate_basis R m).

(** Source for [legendre_fourier_moments]: the cosine and
    sine moments of the gradient of a test are rank-one maps
    with the frequency as source covector, Federer 4.1.1,
    p. 346, for the Fourier argument behind 5.2.3, p. 534. *)
Theorem legendre_fourier_moments :
  exists sg ta : X -> Y, forall w : X,
    legendre_hom_integral (fun x => C (B x w) *: D x) (r1 w (sg w)) /\
    legendre_hom_integral (fun x => S (B x w) *: D x) (- r1 w (ta w)).
Proof.
have hNS : norm_class GR GR (fun _ => True) (fun t => - S t) 0%N.
  have h := @norm_class_scale R R^o R^o NR NR GR GR (fun _ => True) S (-1) 0
    (@norm_class_lower R R^o R^o NR NR GR GR (fun _ => True) S 1 0 isT
      (@circular_sine_class_one R)).
  have -> : (fun t : R => - S t) = (fun t : R^o => -1 *: (S t : R^o)).
    by apply: funext=> t; rewrite scaleN1r.
  exact: h.
have hC0 : norm_class GR GR (fun _ => True) C 0%N :=
  @norm_class_lower R R^o R^o NR NR GR GR (fun _ => True) C 1 0 isT
    (@circular_cosine_class_one R).
have hCos w : exists y : Y, forall i j,
    is_measure_integral mu (real_total_integrand
      (fun x : T => C (B x w) * D x (e i) j)) (B (e i) w * y j)%:E.
  have /choice [s hs] : forall j : 'I_k, exists s : R,
      is_measure_integral mu
        (real_total_integrand (fun x : T => - S (B x w) * theta x j)) s%:E.
    move=> j.
    have [s [hs _]] := legendre_fourier_scalar w 0 j
      (@circular_cosine_class_one R) hNS (@circular_cosine_full_differential R).
    by exists s.
  exists [ffun j => - s j]=> i j.
  have [s' [hs' hi]] := legendre_fourier_scalar w (e i) j
    (@circular_cosine_class_one R) hNS (@circular_cosine_full_differential R).
  have hss : s' = s j.
    by case: (measure_integral_unique hs' (hs j)).
  by rewrite ffunE mulrN -hss.
have hSin w : exists y : Y, forall i j,
    is_measure_integral mu (real_total_integrand
      (fun x : T => S (B x w) * D x (e i) j)) (- (B (e i) w * y j))%:E.
  have /choice [s hs] : forall j : 'I_k, exists s : R,
      is_measure_integral mu
        (real_total_integrand (fun x : T => C (B x w) * theta x j)) s%:E.
    move=> j.
    have [s [hs _]] := legendre_fourier_scalar w 0 j
      (@circular_sine_class_one R) hC0 (@circular_sine_full_differential R).
    by exists s.
  exists [ffun j => s j]=> i j.
  have [s' [hs' hi]] := legendre_fourier_scalar w (e i) j
    (@circular_sine_class_one R) hC0 (@circular_sine_full_differential R).
  have hss : s' = s j.
    by case: (measure_integral_unique hs' (hs j)).
  by rewrite ffunE -hss.
have /choice [sg hsg] := hCos.
have /choice [ta hta] := hSin.
exists sg, ta=> w; split=> i j.
- have -> : (fun x : T => (C (B x w) *: D x) (e i) j) =
      (fun x : T => C (B x w) * D x (e i) j).
    by apply: funext=> x; rewrite hom_scaleE ffunE.
  have -> : r1 w (sg w) (e i) j = B (e i) w * sg w j.
    by change ((B (e i) w *: sg w) j = B (e i) w * sg w j); rewrite ffunE.
  exact: hsg.
- have -> : (fun x : T => (S (B x w) *: D x) (e i) j) =
      (fun x : T => S (B x w) * D x (e i) j).
    by apply: funext=> x; rewrite hom_scaleE ffunE.
  have -> : (- r1 w (ta w)) (e i) j = - (B (e i) w * ta w j).
    rewrite -scaleN1r hom_scaleE ffunE.
    change (-1 * (B (e i) w *: ta w) j = - (B (e i) w * ta w j)).
    by rewrite ffunE mulN1r.
  exact: hta.
Qed.
End FourierPairing.
