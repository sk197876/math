(** Federer (1969), 4.3.11, p. 448: the transverse chart satisfies
    the growth hypothesis of 4.3.10, pp. 447–448, with exponent one.
    On the compact chart, the target inverse image is contained in
    a Cartesian rectangle. Use 2.6.5, p. 120, and the Lipschitz
    Hausdorff measure estimate of 2.10.11, p. 176. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions EuclideanHausdorffLebesgue EuclideanBlockCoordinates
  EuclideanBlockLinearMaps EuclideanBlockMeasure EuclideanBallVolume EuclideanClosedBallVolume
  LipschitzUP MetricClosedBalls HausdorffMeasure HausdorffRestrictedLipschitz
  MeasureUP MeasureBasic MeasurePushforward ProductMeasure TopologicalBorel BorelRegularMeasureUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section ChartGrowth.
Variable R : realType.
Variables N n k : nat.
Local Notation E d := (inner_metric_space (@euclidean_inner_productP R d)).
Local Notation X := (E N).
Local Notation Y := (E n).
Local Notation Z := (E k).
Local Notation Q := (E (n+k)).
Local Notation H d := (@hausdorff_measure R X d).
Local Notation Leb d := (@euclidean_lebesgue_measure R d).
Local Notation hLeb d := (euclidean_lebesgue_is_measure R d).
Local Notation p := (@euclidean_first_block R n k).
Local Notation q := (@euclidean_last_block R n k).
Variables (f : X -> Y) (psi : Q -> X) (K : set Q) (W : set Z) (S : set X).
Variables (mu : set X -> \bar R) (a L : R).
Hypotheses (hMu : is_measure mu) (ha : (0 <= a)%R)
  (hL : @is_metric_lipschitz_bound R Q X K psi L).
Hypotheses (hW : (Leb k W < +oo)%E) (hWM : measure_measurable (Leb k) W)
  (hSpace : S `<=` (psi @` K))
  (hProjection : forall x, K x -> f (psi x) = p x)
  (hSecond : forall x, K x -> W (q x)).
Hypothesis hDom : forall A, A `<=` S -> mu A <= a%:E * H (n+k) A.
Local Notation c := ((a * L^+(n+k) * fine (Leb k W))%R).

(** Source for [slice_transverse_chart_measure_bound]: the growth
    estimate in the coordinates of Federer 4.3.11, p. 449. This
    bounds every target inverse image used in 4.3.10, p. 447. *)
Lemma slice_transverse_chart_measure_bound (D : set Y) : measure_measurable (Leb n) D ->
  mu ((f @^-1` D) `&` S) <= c%:E * Leb n D.
Proof.
move=> hD.
pose A := (p @^-1` D) `&` K.
pose B := (f @^-1` D) `&` S.
have hSub : B `<=` (psi @` A).
  move=> x [hx hS]; have [u hu hux] := @hSpace x hS.
  exists u; last exact: hux.
  split=> //.
  by change (D (p u)); rewrite -(@hProjection u hu) hux; exact: hx.
have hA : A `<=` K by move=> x [].
have hRect : A `<=` (@euclidean_block_split R n k) @^-1` (D `*` W).
  by move=> x [hx hK]; split; [exact: hx|exact: @hSecond x hK].
have hRectB := @measure_mono R Q (Leb (n+k)) (hLeb (n+k)) _ _ hRect.
change (is_true (Leb (n+k) A <= measure_pushforward (@euclidean_block_split R n k)
  (Leb (n+k)) (D `*` W))) in hRectB.
rewrite euclidean_block_measure in hRectB.
have hProduct := @product_measure_rectangle_bound R Y Z (Leb n) (Leb k) (hLeb n) (hLeb k) D W hD hWM.
have hVol := le_trans hRectB hProduct.
have hImage := @hausdorff_lipschitz_on_bound R Q X K psi L (n+k) A hL hA.
have eH : @hausdorff_measure R Q (n+k) A = Leb (n+k) A :=
  (euclidean_hausdorff_spherical_lebesgue A).1.
rewrite eH in hImage.
have hH := @hausdorff_measure_is_measure R X (n+k).
have hB := @measure_mono R X (H (n+k)) hH _ _ hSub.
have hP := le_trans hB hImage.
have haE : 0 <= a%:E by rewrite lee_fin.
have hLE : 0 <= ((L^+(n+k))%R)%:E by rewrite lee_fin exprn_ge0 //; exact: hL.1.
have hBoth := le_trans (@hDom B (fun x hx=>hx.2))
  (lee_pmul haE (measure_nonnegative hH B) (lexx _) hP).
apply: le_trans hBoth _.
have hAE := measure_nonnegative (hLeb (n+k)) A.
have hAll := lee_pmul haE (mule_ge0 hLE hAE) (lexx (a%:E)) (lee_pmul hLE hAE (lexx _) hVol).
have hFin : Leb k W \is a fin_num by rewrite (ge0_fin_numE (measure_nonnegative (hLeb k) W)).
rewrite -{1}(fineK hFin) in hAll.
move: hAll.
by rewrite [Leb n D * (fine (Leb k W))%:E]muleC !muleA !EFinM.
Qed.

(** Source for [slice_transverse_chart_ball_growth]: the ball bound
    with exponent one in Federer 4.3.11, p. 448. The volume is
    α(n)r^n by 2.7.16, p. 135. *)
Corollary slice_transverse_chart_ball_growth (y : Y) r : (0 < r)%R ->
  mu ((f @^-1` metric_closed_ball y r) `&` S) <=
    ((c * euclidean_unit_ball_volume R n * r^+n)%R)%:E.
Proof.
move=> hr.
have hMeas := borel_regular_borel_measurable (hLeb n) (euclidean_lebesgue_borel_regular R n)
  (closed_borel_set (@metric_closed_ball_closed R [the metricType R of Y] y r)).
have h := @slice_transverse_chart_measure_bound (metric_closed_ball y r) hMeas.
by rewrite (@euclidean_closed_ball_normalized_volume R n y r (ltW hr)) -EFinM mulrA in h.
Qed.
End ChartGrowth.
