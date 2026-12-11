(** Giusti (2003), section 10.4, equation (10.63). Apply
    Theorem 2.14 to each column of the Hessian of the selected
    zero-trace Laplace solution on the unit ball. *)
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
  RadialHolderExtensionPolar MeasureAlmostUP MeasureIntegralGraphEquivalence.
From Giusti2003 Require Import StampacchiaMeasurableTruncations StampacchiaEuclideanBallInterpolation
  StampacchiaClosedBallRestriction StampacchiaFiniteMeasureInclusion MarcinkiewiczLevelSplit DirichletEuclideanMeasurability.
From Giusti2003 Require Import DirichletBallPoissonData DirichletPoissonDataBounds DirichletPoissonDataAdditive.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletBallHessianInterpolation.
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
Local Notation ball := [set x : E | `|x| < 1].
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
Local Notation Pp u p := (fun x => real_power (NY (u x)) p).
Local Notation Wp u p := (fun x => real_power (NH (u x)) p).
Local Notation Valid u := (is_measure_measurable_function Mu (partial_function_total (u : E -> YN))).
Local Notation Ltwo u := (exists a, I0 (Pp u 2) a).
Local Notation input u := (Valid u /\ Ltwo u).
Local Notation coord u := (forall j : 'I_k, LY (fun x => u x j)).

Theorem giusti_10_63_unit_ball_hessian_interpolation p : 2 <= p ->
  exists K H0 C (hB : forall x, ball x -> norm_domain_interior NX ball x), 0 <= K /\ 0 <= H0 /\ 0 <= C /\
    forall (g : E -> Y) a, Valid g -> I0 (Pp g p) a ->
    exists P : @giusti_10_63_poisson_data R n k hB K H0 g,
      forall i : 'I_m, exists b, I (Wp (Col (poisson_hessian P) i) p) b /\ 0 <= b <= C*a.
Proof.
move=> hp.
have [K [H0 [hB [hK [hH0 hPack]]]]] := @giusti_10_63_ball_poisson_data R n k.
pose packet g := @giusti_10_63_poisson_data R n k hB K H0 g.
have eB : ball = OB (0:E) 1.
  apply/seteqP; split=> x; by rewrite /metric_open_ball /= metric_sym inner_metric_distanceE subr0 inner_norm_topologyE.
have eMu : Mu = nu by rewrite eB; exact: (@giusti_10_63_closed_ball_restricted_measure R m (0:E) 1 ltr01).
have eCap z s : mu (Closed `&` OB z s) = mu (OB (0:E) 1 `&` OB z s).
  have eR (U V : set E) : measure_restrict (mu U) V = mu (U `&` V).
    by apply: funext=> S; rewrite /measure_restrict setIA.
  by rewrite -!eR eMu eB.
have hMY (u : X -> Y) : Valid u -> M YT u.
  rewrite eMu=> hu.
  exact: (@measurable_total_borel_postcomposition R E YN YT nu hn u _ hu
    (continuous_borel_function (@euclidean_distribution_norm_to_inner R k))).
have eY (u : X -> Y) : Pp u 2=SY u.
  by apply: funext=> x; rewrite (@real_power_natural_exponent R (NY (u x)) 2 (inner_norm_nonnegative hY _)).
have eH (u : X -> H) : Wp u 2=SH u.
  by apply: funext=> x; rewrite (@real_power_natural_exponent R (NH (u x)) 2 (inner_norm_nonnegative hH _)).
have hCoords (u : X -> Y) : input u -> coord u.
  move=> [hu [a ha]].
  apply: (@giusti_10_63_volume_load_coordinate_quadratic R n k u (hMY u hu)).
  by exists a; rewrite -eY -eMu.
pose available (u : X -> Y) := inhabited (packet u).
pose pick (u : X -> Y) (hu : available u) : packet u :=
  proj1_sig (@cid (packet u) (fun _ => True) (match hu with inhabits P => ex_intro _ P Logic.I end)).
pose T (i : 'I_m) (u : X -> Y) : X -> H :=
  match pselect (available u) with
  | left hu => Col (poisson_hessian (pick u hu)) i
  | right _ => fun _ => 0
  end.
have hGet (u : X -> Y) : coord u -> exists P : packet u, forall i, T i u=Col (poisson_hessian P) i.
  move=> hU.
  have hu : available u := hPack u hU.
  rewrite /T; case: pselect=> h.
  - by exists (pick u h).
  by exfalso; exact: h hu.
have hM i u : input u -> is_measure_measurable_function Mu (partial_function_total (T i u : E -> HN)).
  move=> hu.
  have [P hP] := hGet u (hCoords u hu).
  have [b [hb _]] := giusti_10_63_poisson_columns_quadratic P.
  rewrite (hP i) eMu.
  exact: (@elliptic_inner_norm_measurable R E nu H dotH hH _ hn (hb i).1).
have hAdd i u v : input u -> input v -> measure_almost_everywhere Mu
    [set x : E | T i (fun y => u y+v y) x=T i u x+T i v x].
  move=> hu hv.
  pose w x := u x+v x.
  have hW : coord w.
    move=> j.
    have e0 : (fun x => w x j) = fun x => u x j+v x j by apply: funext=> x; rewrite /w ffunE.
    rewrite e0.
    exact: (@total_scalar_lp_add R E nu hn (2:R)%:E _ _ (hCoords u hu j) (hCoords v hv j)).
  have hMW := @giusti_10_61_euclidean_value_measurable R E k nu hn w (fun j => (hW j).2.1).
  have [Pu hU] := hGet u (hCoords u hu).
  have [Pv hV] := hGet v (hCoords v hv).
  have [Pw0 hW0] := hGet w hW.
  rewrite eMu -/w (hW0 i) (hU i) (hV i).
  exact: (@giusti_10_63_poisson_data_additive_hessian R n k hB K H0 u v Pu Pv Pw0 (hMY u hu.1) (hMY v hv.1) hMW i).
have hTwo i u a : Valid u -> I0 (Pp u 2) a ->
    exists b, I0 (Wp (T i u) 2) b /\ b <= (Num.sqrt K)^+2*a.
  move=> hu ha.
  have hInput : input u by split=> //; exists a.
  have [P hP] := hGet u (hCoords u hInput).
  have [b [hb _]] := giusti_10_63_poisson_columns_quadratic P.
  rewrite eMu eY in ha.
  have e0 := EFin_inj (measure_integral_unique ha (poisson_load_quadratic P)).
  exists (b i); rewrite eMu eH (hP i) sqr_sqrtr // e0.
  exact: (conj (hb i).2.1 (andP (hb i).2.2).2).
have [B0 [hB0 hOsc]] := @giusti_10_63_poisson_column_campanato R n k hB K H0 hK hH0.
have hBound i u B : input u -> 0 <= B -> (forall x, NY (u x) <= B) ->
    forall (z : E) s, Closed z -> 0 < s -> exists L b,
      is_measure_integral (mu (Closed `&` OB z s)) (real_total_integrand (fun x => (NH (T i u x-L))^+2)) b%:E /\
      b <= (Num.sqrt B0*B)^+2*s^+m.
  move=> hu hB' hU z s hz hs.
  have [P hP] := hGet u (hCoords u hu).
  have [L [b [hb hQ]]] := @hOsc u P B (hMY u hu.1) hB' hU z s hz hs i.
  exists L,b.
  by rewrite eCap (hP i) exprMn sqr_sqrtr.
have hBasis := @hom_rank_one_baseP R X Y m k e (@coordinate_basisP R m)
  (@coordinate_basis R k) (@coordinate_basisP R k).
have hSep := @finite_norm_metric_separable R H NH GH _ _ hBasis.
have hComplete := @finite_norm_metric_complete R H NH GH _ _ hBasis.
have hTrunc u a : Valid u -> Valid (giusti_marcinkiewicz_upper NY u a) /\ Valid (giusti_marcinkiewicz_lower NY u a).
  exact: (@giusti_2_14_measurable_truncations R E Y NY GY Mu (hm Closed) u a).
have hV0 := ltW (@euclidean_unit_ball_volumeE R m).2.
have hVol : Mu setT = V0%:E.
  by rewrite eMu eB /measure_restrict setIT elliptic_open_ball_measure // expr1n mulr1.
have hIp i : exists C, 0 <= C /\ forall u a, Valid u -> I0 (Pp u p) a ->
    exists b, I0 (Wp (T i u) p) b /\ 0 <= b <= C*a.
  have [hp'|hp'] := eqVneq p 2.
  - exists K; split=> // u a hu ha.
    rewrite hp' in ha *.
    have [b [hb hB2]] := @hTwo i u a hu ha.
    have hn0 := @total_integral_nonnegative R E Mu _ _ (hm Closed) (fun x => real_power_nonnegative _ _) hb.
    rewrite lee_fin in hn0.
    exists b; split=> //.
    rewrite sqr_sqrtr // in hB2.
    by apply/andP; split.
  have h2p : 2 < p by rewrite lt_neqAle eq_sym hp' hp.
  exact: (@giusti_10_63_euclidean_ball_interpolation_on_domain R m Y H NY NH GY GH hSep hComplete
    (fun u => Valid u) hTrunc (T i) (hAdd i) (hM i) (Num.sqrt K) (Num.sqrt B0) (sqrtr_ge0 _) (sqrtr_ge0 _)
    (hTwo i) (hBound i) p h2p).
have [C hC] := choice hIp.
pose C0 := \sum_i C i.
have hC0 : 0 <= C0 by apply: sumr_ge0=> i _; exact: (hC i).1.
exists K,H0,C0,hB; split=> //; split=> //; split=> // g a hg ha.
have ha0 : 0 <= a.
  have h := @total_integral_nonnegative R E Mu _ _ (hm Closed) (fun x => real_power_nonnegative _ _) ha.
  by rewrite lee_fin in h.
have hInput : input g.
  split=> //.
  have [eP|hNe] := eqVneq p 2.
  - exists a; by rewrite eP in ha.
  have hP : 2 < p by rewrite lt_neqAle eq_sym hNe hp.
  have [b [_ [hb _]]] := @giusti_2_14_lower_moment_bound R E Mu (hm Closed)
    (fun x => NY (g x)) V0 2 p a hV0 hVol (ltr0n R 2) hP (fun x => inner_norm_nonnegative hY _) ha.
  by exists b.
have [P hP] := hGet g (hCoords g hInput).
exists P=> i.
have [b [hb /andP[hb0 hbC]]] := (hC i).2 g a hg ha.
rewrite (hP i) eMu in hb.
exists b; split=> //; apply/andP; split=> //.
apply: le_trans hbC (@ler_wpM2r R _ ha0 _ _ _).
rewrite /C0 (bigD1 i) //= lerDl.
by apply: sumr_ge0=> j _; exact: (hC j).1.
Qed.
End DirichletBallHessianInterpolation.
