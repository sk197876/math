(** Federer (1969), 4.1.28, p. 386, last line: the set on which the
    actual metric density exists and is positive serves as the carrier
    in (5) implies (4). The value +infinity, when it occurs, belongs
    to this set. The orientation and integral require finite values
    only almost everywhere. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import PartialFunctionUP MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureNullModification MeasurableAlmostModification
  MeasureRestriction BorelRegularMeasureUP MetricDensities MetricDensityZero
  MetricClosedBalls MetricOpenShrinking HausdorffMeasure HausdorffSphericalComparison
  SphericalMetricDensityTheorems RectifiableSetUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [positive_metric_density_carrier]: the set B in the last line
    of the proof of Federer 4.1.28, p. 386. Membership requires an actual
    value of the partial density of 2.10.19, p. 181. *)
Definition positive_metric_density_carrier (R : realType) (X : metricType R)
    m (mu : set X -> \bar R) : set X :=
  [set x | exists t : \bar R, partial_function_graph (metric_density m mu) x t /\ (0 < t)%E].

(** Source for [positive_metric_density_carrier_closed_support]:
    the pointwise containment B in spt T needed in condition (4) of
    Federer 4.1.28, p. 385. Outside a closed carrier all sufficiently
    small balls have measure zero. *)
Lemma positive_metric_density_carrier_closed_support (R : realType)
    (X : metricType R) m (mu : set X -> \bar R) (K : set X) :
  is_measure mu -> closed K -> measure_almost_everywhere mu K ->
  positive_metric_density_carrier m mu `<=` K.
Proof.
move=> hMu hClosed hCarried x [t [hValue hPositive]].
apply: contrapT => hNot.
have [d [hd hBall]] := @metric_open_contains_closed_ball R X (~` K) x
  (closed_openC hClosed) hNot.
have hZero : upper_metric_density m mu x = 0%E.
  apply: (@metric_upper_density_zero_iff_small R X m mu x hMu).2 => e he.
  exists d; split; first exact hd.
  move=> r /andP [hr hrd].
  have hSmall : mu (metric_closed_ball x r) = 0%E.
    apply: (measure_null_subset hMu _ hCarried) => y hy.
    apply: hBall; exact: le_trans hy (ltW hrd).
  by rewrite /metric_ball_density hSmall mul0e lee_fin; exact: ltW he.
have ht : t = 0%E := eq_trans (esym (proj1 hValue)) hZero.
by rewrite ht ltxx in hPositive.
Qed.

(** Source for [positive_metric_density_carrier_restriction]: Federer's
    choice of B in 4.1.28, p. 386, last line. On any measurable
    rectifiable carrier where the weight is positive almost everywhere,
    the restrictions of Hausdorff measure to the two sets agree on
    every subset. Off the carrier apply 2.10.19(4), p. 181. *)
Theorem positive_metric_density_carrier_restriction (R : realType)
    (X : metricType R) m (mu : set X -> \bar R) (B : set X) :
  let H := @hausdorff_measure R X m in
  let D := positive_metric_density_carrier m mu in
  is_measure mu -> is_borel_regular_measure mu -> (mu setT < +oo)%E ->
  measure_measurable mu B -> measure_almost_everywhere mu B ->
  measure_measurable H B -> measure_almost_everywhere (measure_restrict H B) D ->
  measure_measurable H D /\ measure_restrict H D = measure_restrict H B.
Proof.
move=> H D hMu hReg hFinite hBMu hCarried hB hOn.
have hH := @hausdorff_measure_is_measure R X m.
have hRestr : measure_restrict mu B = mu.
  apply: funext => A; rewrite /measure_restrict.
  apply: (@measure_null_modification_value R X mu hMu _ _ (~` B) hCarried)
    => x hAt.
  have hBx : B x by apply: contrapT => hNo; exact: hAt hNo.
  split; [by move=> [_ hx]|by move=> hx; split].
pose Zero := [set x | partial_function_graph (metric_density m mu) x 0%E].
have hOffS := @federer_2_10_19_4 R X m mu B hMu hReg hBMu
  (le_lt_trans (measure_mono hMu (subsetT B)) hFinite).
rewrite hRestr in hOffS.
have hOff : measure_almost_everywhere_on H (~` B) Zero.
  have hBound := @hausdorff_measure_le_spherical_measure R X m ((~` B) `\` Zero).
  change (@spherical_measure R X m ((~` B) `\` Zero) = 0%E) in hOffS.
  change (@hausdorff_measure R X m ((~` B) `\` Zero) = 0%E).
  rewrite hOffS in hBound; apply/eqP.
  by rewrite eq_le hBound (measure_nonnegative hH).
have hSame : measure_almost_everywhere H [set x | B x <-> D x].
  have hOnB : measure_almost_everywhere_on H B D := hOn.
  apply: (measure_almost_everywhere_mono hH _
    (measure_almost_everywhere_and hH ((measure_almost_everywhere_on_implication H B D).1 hOnB)
      ((measure_almost_everywhere_on_implication H (~` B) Zero).1 hOff))) => x [hon hoff].
  split; first exact hon.
  move=> [t [ht hpos]]; apply: contrapT => hNo.
  have ht0 : t = 0%E := partial_function_single_valued ht (hoff hNo).
  by rewrite ht0 ltxx in hpos.
pose N := ~` [set x | B x <-> D x].
have hOutside x : ~ N x -> (B x <-> D x).
  by move=> h; apply: contrapT => hNo; exact: h hNo.
split; first exact: (@measurable_set_null_modification R X H hH B D N hSame hOutside hB).
apply: funext => A; rewrite /measure_restrict.
apply: (@measure_null_modification_value R X H hH _ _ N hSame) => x hx.
have hBD := hOutside x hx.
split=> [[hd hA]|[hb hA]]; split=> //.
- exact: hBD.2 hd.
- exact: hBD.1 hb.
Qed.

(** Source for [measure_rectifiable_equal_restriction]: transfer of
    rectifiability from a measurable carrier to the positive-density set
    in Federer 4.1.28, p. 386, by the definition in 3.2.14(4), p. 252. *)
Lemma measure_rectifiable_equal_restriction (R : realType) (X : metricType R)
    (mu : set X -> \bar R) m (B D : set X) :
  measure_restrict mu D = measure_restrict mu B ->
  is_measure_m_rectifiable mu m B -> is_measure_m_rectifiable mu m D.
Proof.
move=> hEqual [[hMu [F [hF hAlmost]]] hFinite].
have hMass : mu D = mu B.
  have h := congr1 (fun nu : set X -> \bar R => nu setT) hEqual.
  by rewrite /measure_restrict !setIT in h.
split; last by rewrite hMass.
split; first exact hMu.
exists F; split; first exact hF.
exact: (eq_trans (congr1 (fun nu : set X -> \bar R => nu (~` F)) hEqual) hAlmost).
Qed.
