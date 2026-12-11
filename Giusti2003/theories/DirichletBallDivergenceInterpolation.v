(** Giusti (2003), section 10.3, Theorem 10.15.
    Interpolate the actual Dirichlet solution operator for
    divergence data on the ball, specialising to the Laplace
    system used in the perturbation argument. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp functions
  classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts HilbertFormCompactness RealNormUP NormMetric HomCompositionDeterminant
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  EuclideanCoordinateMetric FiniteCoordinates FieldCoordinateFunctional Hom NormDifferentialUP
  CoveringFamilyUP MetricClosedBalls EllipticInwardBalls MeasureUP MeasureRestriction MeasureIntegralUP
  SummableRealFunctionUP PartialFunctionBasic MeasurableFunctionUP TotalScalarLpUP
  ExtendedRealOrderLimit EllipticSystemForms CurrentMapDifferential ClassOneWeakHarmonic MeasureIntegralUniqueness.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import DirichletGradientAssembly BoundaryTangentialGradientMoment BoundaryScalarProjectionMoment.
From Federer Require Import EuclideanBallVolume EllipticL2 FiniteNormMetricPolish
  EuclideanDistributionMeasureContext BorelFunctionBasic MeasurableTotalBasic
  TotalScalarLpClosure TotalScalarLpLattice RealPower RealPowerNaturalHausdorff FiniteBorelProductRestriction
  RadialHolderExtensionPolar MeasureAlmostUP MeasureAlmostBasic MeasureIntegralGraphEquivalence.
From Giusti2003 Require Import StampacchiaMeasurableTruncations StampacchiaEuclideanBallInterpolation
  StampacchiaClosedBallRestriction StampacchiaFiniteMeasureInclusion MarcinkiewiczLevelSplit DirichletEuclideanMeasurability.
From Giusti2003 Require Import DirichletBallPoissonData DirichletPoissonDataBounds DirichletPoissonDataAdditive.
From Federer Require Import NormOpenDomainLaws NormMetricScaleContinuity.
From Giusti2003 Require Import BoundaryMeasurableScalarProduct BoundaryHessianCentredComparison BoundaryBoundedVolumeMoments.
From Giusti2003 Require Import DirichletDivergenceData DirichletDivergenceDataAdditive DirichletBallDivergenceCampanato.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletBallDivergenceInterpolation.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation e := (@coordinate_basis R m).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation ball := [set x : E | NX (x-(0:E)) < 1].
Local Notation hU := (@norm_open_ball_domain_interior R X NX (inner_norm_real_norm hX) (0:E) 1).
Local Notation nu := (measure_restrict Leb ball).
Local Notation hn := (measure_restrict_is_measure hLeb ball).
Local Notation I f a := (is_measure_integral nu (real_total_integrand f) a%:E).
Local Notation M V f := (is_measure_measurable_function nu (partial_function_total (f : E -> V))).
Local Notation LY := (total_scalar_lp nu (2:R)%:E).
Local Notation D f := (@current_map_differential R m k ball f).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation SY f := (fun x => (NY (f x))^+2).
Local Notation SH f := (fun x => (NH (f x))^+2).
Local Notation Hessian := ('I_m -> 'I_m -> 'I_k -> X -> R).
Local Notation total W := (fun x => \sum_(i < m) \sum_(l < m) \sum_(j < k) (W i l j x)^+2).

Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation YN := (real_norm_metric_space GY).
Local Notation HN := (real_norm_metric_space GH).
Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Local Notation Col W := (fun i x => build (fun l j => W l i j x)).
Local Notation V0 := (@euclidean_unit_ball_volume R m).
Local Notation OB := (@metric_open_ball R E).
Local Notation Closed := (@metric_closed_ball R E (0:E) 1).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation Mu := (mu Closed).
Local Notation I0 f a := (is_measure_integral Mu (real_total_integrand f) a%:E).
Local Notation Pp f p := (fun x => real_power (NH (f x)) p).
Local Notation Valid f := (is_measure_measurable_function Mu (partial_function_total (f : E -> HN))).
Local Notation input f := (Valid f /\ exists a, I0 (Pp f 2) a).
Local Notation packet f := (@giusti_10_57_divergence_data R n k (0:E) 1 f).

Theorem giusti_10_15_unit_ball_laplace_divergence_gradient p : 2 <= p ->
  exists C, 0 <= C /\ forall (f : E -> H) a, Valid f -> I0 (Pp f p) a ->
    exists P : packet f,
    exists b, I (Pp (divergence_gradient P) p) b /\ 0 <= b <= C*a.
Proof.
move=> hp.
have eB : ball = OB (0:E) 1.
  apply/seteqP; split=> x; by rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
have eMu : Mu = nu by rewrite eB; exact: (@giusti_10_63_closed_ball_restricted_measure R m (0:E) 1 ltr01).
have eCap z s : mu (Closed `&` OB z s) = mu (OB (0:E) 1 `&` OB z s).
  have eR (U V : set E) : measure_restrict (mu U) V = mu (U `&` V).
    by apply: funext=> S; rewrite /measure_restrict setIA.
  by rewrite -!eR eMu eB.
have hBasis := @hom_rank_one_baseP R X Y m k e (@coordinate_basisP R m)
  (@coordinate_basis R k) (@coordinate_basisP R k).
have hSep := @finite_norm_metric_separable R H NH GH _ _ hBasis.
have hComplete := @finite_norm_metric_complete R H NH GH _ _ hBasis.
have hMeas (f : X -> H) : Valid f -> M HT f.
  rewrite eMu=> hf.
  pose id0 (v : HN) : HT := v.
  have hC : continuous id0.
    apply: (@metric_fixed_lipschitz_continuous R HN HT id0 1 ler01)=> x y.
    by rewrite inner_metric_distanceE real_norm_metric_distanceE mul1r.
  exact (@measurable_total_borel_postcomposition R E HN HT nu hn f id0 hf (continuous_borel_function hC)).
have eH (f : X -> H) : Pp f 2=SH f.
  by apply: funext=> x; rewrite (@real_power_natural_exponent R (NH (f x)) 2 (inner_norm_nonnegative hH _)).
pose available (f : X -> H) := inhabited (packet f).
pose pick (f : X -> H) (hf : available f) : packet f :=
  proj1_sig (@cid (packet f) (fun _ => True) (match hf with inhabits P => ex_intro _ P Logic.I end)).
pose T (f : X -> H) : X -> H :=
  match pselect (available f) with
  | left hf => divergence_gradient (pick f hf)
  | right _ => fun _ => 0
  end.
have hGet (f : X -> H) b : M HT f -> I (SH f) b ->
    exists P : packet f, T f=divergence_gradient P.
  move=> hf hb.
  have ha := @giusti_10_57_ball_laplace_divergence_data R n k (0:E) 1 f b ltr01 (conj hf hb).
  rewrite /T; case: pselect=> h.
  - by exists (pick f h).
  by exfalso; exact: h ha.
have hInput f : input f -> exists P : packet f, T f=divergence_gradient P.
  move=> [hf [b hb]]; rewrite eMu eH in hb.
  exact: (@hGet f b (hMeas f hf) hb).
have hM f : input f -> is_measure_measurable_function Mu (partial_function_total (T f : E -> HN)).
  move=> hf; have [P ->] := hInput f hf.
  rewrite eMu.
  exact: (@elliptic_inner_norm_measurable R E nu H dotH hH _ hn (divergence_gradient_quadratic P).1).
have hAdd u v : input u -> input v ->
    measure_almost_everywhere Mu [set x : E | T (fun y => u y+v y) x=T u x+T v x].
  move=> hu hv.
  have [Pu hUu] := hInput u hu.
  have [Pv hVv] := hInput v hv.
  pose w x := u x+v x.
  have hu0 := divergence_load_quadratic Pu.
  have hv0 := divergence_load_quadratic Pv.
  have hw := @giusti_10_1_measurable_field_sum R E H dotH hH nu hn hSep u v hu0.1 hv0.1.
  have e0 (G : X -> H) : (fun x => (NH (G x-0))^+2)=SH G by apply: funext=> x; rewrite subr0.
  have [b [hb _]] := @giusti_10_39_shifted_column_comparison R E m k nu hn w u v 0
    (divergence_load_moment Pu) (divergence_load_moment Pv) (fun x => erefl _) hw
    ltac:(by rewrite e0; exact: hu0.2) hv0.2.
  have [Pw hWw] := @hGet w b hw ltac:(by rewrite e0 in hb).
  rewrite eMu -/w hWw hUu hVv.
  exact: (@giusti_10_57_divergence_data_additive_gradient R n k (0:E) 1 u v Pu Pv Pw).
have hTwo u a : Valid u -> I0 (Pp u 2) a ->
    exists b, I0 (Pp (T u) 2) b /\ b <= (Num.sqrt (2:R))^+2*a.
  move=> hu ha.
  have [P hP] := hInput u (conj hu (ex_intro _ a ha)).
  rewrite eMu eH in ha.
  have e0 := EFin_inj (measure_integral_unique ha (divergence_load_quadratic P).2).
  exists (divergence_gradient_moment P).
  rewrite eMu eH hP sqr_sqrtr ?ler0n // e0.
  exact: (conj (divergence_gradient_quadratic P).2 (divergence_energy_bound P)).
pose B := [set x : E | `|x|<1].
have eU : ball=B by apply/seteqP; split=> x; rewrite /= subr0.
have hB : forall x, B x -> norm_domain_interior NX B x by rewrite -eU; exact: hU.
have [K [hK hOsc]] := @giusti_10_57_actual_ball_gradient_campanato R n k 1 ltr01 hB.
have hV0 := ltW (@euclidean_unit_ball_volumeE R m).2.
have hVol : Mu setT = V0%:E.
  by rewrite eMu eB /measure_restrict setIT elliptic_open_ball_measure // expr1n mulr1.
pose Ch := 4*V0+1.
have hCh : 0 <= Ch := addr_ge0 (mulr_ge0 (ler0n R 4) hV0) ler01.
pose Cb := K*Ch.
have hCb : 0 <= Cb := mulr_ge0 hK hCh.
have hBound u B0 : input u -> 0 <= B0 -> (forall x, NH (u x) <= B0) ->
    forall z s, Closed z -> 0 < s -> exists L b,
      is_measure_integral (mu (Closed `&` OB z s)) (real_total_integrand (fun x => (NH (T u x-L))^+2)) b%:E /\
      b <= (Num.sqrt Cb*B0)^+2*s^+m.
  move=> hu hB0 hMax z s hz hs.
  have [P hP] := hInput u hu.
  have hLoad := divergence_load_quadratic P.
  have hAE : measure_almost_everywhere nu [set x : E | NH (u x) <= B0].
    apply: (@measure_almost_everywhere_mono R E nu hn setT _ _ (measure_almost_everywhere_true hn)).
    by move=> x _; exact: hMax.
  have hMu : nu setT=V0%:E by rewrite -eMu.
  have [a [ha /andP[_ haB]]] := @giusti_10_63_bounded_volume_square_moment R E H dotH hH
    nu hn V0 B0 u hB0 hMu hLoad.1 hAE.
  have eLoad := EFin_inj (measure_integral_unique hLoad.2 ha).
  pose b := divergence_gradient_moment P.
  pose c := divergence_value_moment P.
  have hbB : b <= 2*(B0^+2*V0).
    apply: le_trans (divergence_energy_bound P) _.
    by rewrite eLoad (ler_wpM2l (ler0n R 2)).
  have hcB : c <= b by move: (divergence_poincare P); rewrite expr1n mul1r.
  pose E0 := Ch*B0^+2.
  have he0 : 0 <= E0 := mulr_ge0 hCh (sqr_ge0 _).
  have hBB : c+b+B0^+2 <= E0.
    have h := lerD (@lerD R _ _ _ _ (le_trans hcB hbB) hbB) (lexx (B0^+2)).
    have e0 : 2*(B0^+2*V0)+2*(B0^+2*V0)+B0^+2=E0 by rewrite /E0 /Ch; ring.
    by rewrite e0 in h.
  have hbB0 : b <= E0.
    have hc0 := @total_integral_nonnegative R E nu _ _ hn (fun x => sqr_ge0 _)
      (divergence_value_quadratic P).2.
    rewrite lee_fin in hc0.
    apply: le_trans _ hBB.
    have h := lerD (lerD hc0 (lexx b)) (sqr_ge0 B0).
    by rewrite add0r addr0 in h.
  have hfB : B0^+2*V0 <= E0.
    have h : V0 <= 4*V0 by rewrite -{1}(mul1r V0); exact: (@ler_wpM2r R V0 hV0 _ _ (ler1n R 4)).
    have hV : V0 <= Ch by apply: le_trans h _; rewrite /Ch lerDl ler01.
    rewrite /E0 (mulrC Ch (B0^+2)).
    exact: (@ler_wpM2l R _ (sqr_ge0 B0) _ _ hV).
  have hD (Q0 : forall U : set E, (forall x, U x -> norm_domain_interior NX U x) -> Prop)
      (U V : set E) (h0 : forall x, U x -> norm_domain_interior NX U x)
      (h1 : forall x, V x -> norm_domain_interior NX V x) :
      U=V -> Q0 U h0 -> Q0 V h1.
    move=> e; subst V.
    by have -> : h1=h0 by apply: Prop_irrelevance.
  have hW i j : @has_weak_derivative R m B hB 1%N (gt_one_coordinate_multiindex i)
      (fun x => divergence_value P x j) (fun x => divergence_gradient P x (e i) j).
    exact: (@hD (fun U h => @has_weak_derivative R m U h 1%N (gt_one_coordinate_multiindex i)
      (fun x => divergence_value P x j) (fun x => divergence_gradient P x (e i) j))
      ball B hU hB eU (divergence_weak_gradient P i j)).
  have eU0 : ball = [set x : E | `|x|<1] := eU.
  have [L [b0 [hb0 hQ]]] := @hOsc (divergence_value P) (divergence_gradient P) u (divergence_test P)
    c b (divergence_load_moment P) (divergence_value_error P) (divergence_gradient_error P) B0 E0
    ltac:(by rewrite -eU0; exact: divergence_value_quadratic P)
    ltac:(by rewrite -eU0; exact: divergence_gradient_quadratic P)
    ltac:(by rewrite -eU0; exact: hLoad) hB0 hMax
    ltac:(by rewrite -eU0; exact: divergence_equation P)
    ltac:(by rewrite -eU0; exact: divergence_smooth_test P)
    ltac:(by rewrite -eU0; exact: divergence_value_convergence P)
    ltac:(by rewrite -eU0; exact: divergence_gradient_convergence P)
    (divergence_convergence P).1 (divergence_convergence P).2 hW he0 hbB0 hBB hfB z s hz hs.
  exists L,b0; split; first by rewrite eCap hP.
  have e0 : (Num.sqrt Cb*B0)^+2*s^+m=K*E0*s^+m.
    rewrite exprMn sqr_sqrtr // /Cb /E0; ring.
  by rewrite e0.
have hTrunc u a : Valid u -> Valid (giusti_marcinkiewicz_upper NH u a) /\ Valid (giusti_marcinkiewicz_lower NH u a).
  exact: (@giusti_2_14_measurable_truncations R E H NH GH Mu (hm Closed) u a).
have [C [hC hLp]] : exists C, 0 <= C /\ forall u a, Valid u -> I0 (Pp u p) a ->
    exists b, I0 (Pp (T u) p) b /\ 0 <= b <= C*a.
  have [->|hp'] := eqVneq p 2.
  - exists 2; split; first by rewrite ler0n.
    move=> u a hu ha.
    have [b [hb hQ]] := @hTwo u a hu ha.
    have h0 := @total_integral_nonnegative R E Mu _ _ (hm Closed) (fun x => real_power_nonnegative _ _) hb.
    rewrite lee_fin in h0.
    exists b; split=> //.
    rewrite h0 /=; by move: hQ; rewrite sqr_sqrtr ?ler0n.
  have h2p : 2 < p by rewrite lt_neqAle eq_sym hp' hp.
  exact: (@giusti_10_63_euclidean_ball_interpolation_on_domain R m H H NH NH GH GH hSep hComplete
    (fun u => Valid u) hTrunc T hAdd hM (Num.sqrt 2) (Num.sqrt Cb) (sqrtr_ge0 _) (sqrtr_ge0 _) hTwo hBound p h2p).
exists C; split=> // f a hf ha.
have hInput0 : input f.
  split=> //.
  have [eP|hNe] := eqVneq p 2.
  - exists a; by rewrite eP in ha.
  have hP : 2 < p by rewrite lt_neqAle eq_sym hNe hp.
  have [b [_ [hb _]]] := @giusti_2_14_lower_moment_bound R E Mu (hm Closed)
    (fun x => NH (f x)) V0 2 p a hV0 hVol (ltr0n R 2) hP (fun x => inner_norm_nonnegative hH _) ha.
  by exists b.
have [P hP] := hInput f hInput0.
have [b [hb hBound0]] := @hLp f a hf ha.
rewrite hP eMu in hb.
by exists P,b.
Qed.
End DirichletBallDivergenceInterpolation.
