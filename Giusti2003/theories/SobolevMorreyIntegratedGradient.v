(** Giusti (2003), Theorem 3.8, p. 93. Integrate the gradient
    along all rays from the centre of one of the two balls.
    Fubini, the spatial dilation and Hölder give the integral
    estimate preceding the volume comparison for their lens. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric InnerNorm
  EuclideanBallVolume ClassOneWeakHarmonic MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  MeasureIntegralAlmostEquality MeasureIntegralGraphEquivalence SummableRealFunctionUP SummableRealArithmetic
  SobolevTaylorTimeIntegral SobolevTaylorJoint SobolevTaylorFubini SobolevTaylorSegment
  LebesgueScalarMeasure AffineDilation RealMetricBackground RealPower LpConjugatePair ConjugateExponents
  ProductMeasureUP CoveringFamilyUP TotalScalarLpUP TotalScalarLpFiniteSeminorm
  BorelFunctionUP.
From Giusti2003 Require Import SobolevMorreyDilation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevMorreyIntegratedGradient.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation T := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation hL1 := (@lebesgue_scalar_is_measure R).
Local Notation B := (@sobolev_taylor_time_domain R).
Local Notation nu := (measure_restrict L1 B).
Local Notation hn := (measure_restrict_is_measure hL1 B).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Variable p : R.
Hypotheses (hp : 1 < p) (hmp : m%:R < p).
Local Notation q := (finite_conjugate_exponent p).
Variable x : E.
Variable d : R.
Hypothesis hd : 0 < d.
Local Notation A := (metric_open_ball x d).
Local Notation mu := (measure_restrict Leb A).
Local Notation hm := (measure_restrict_is_measure hLeb A).
Variable g : E -> T.
Hypotheses (hg : total_scalar_lp Leb p%:E g) (hB : is_borel_function g) (hG : continuous g)
  (hNonnegative : forall y, 0 <= g y).
Local Notation point z t := (@affine_dilation R (R_n R m) x (1-t) z).
Local Notation H z t := (if pselect (B t) then d*g (point z t) else 0).
Local Notation hJoint := (fun z : E*T => H z.1 z.2).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation C := (d*(real_power (omega*d^+m) q^-1*finite_total_scalar_lp_norm Leb p%:E g)).

Theorem giusti_3_8_integrated_segment_gradient :
  exists (rem : E -> R) b,
    (forall z, A z -> I nu (fun t => H z t) (rem z)) /\
    I mu rem b /\ 0 <= b <= C/(1-m%:R/p).
Proof.
have eJoint : (fun z : E*T =>
  if pselect (B z.2) then 1%:R * (d^+1 / Num.sqrt ((1`!)%:R : R)) * ((1-z.2)^+0*g (point z.1 z.2)) else 0) = hJoint.
  apply: funext=> z; case: (pselect (B z.2))=> hz //.
  by rewrite ?expr1 ?expr0 ?fact1 ?sqrtr1 ?divr1 ?mul1r.
have hJointMeas := @sobolev_taylor_joint_majorant_measurable R m 0 x d g hd hB.
rewrite eJoint in hJointMeas.
have hVert0 z : A z -> exists c, I nu (fun t => H z t) c.
  move=> hz.
  have [c [_ hI]] := @sobolev_taylor_joint_majorant_segment R m 0 x d g z hz (fun y _ => @hG y).
  exists c.
  have e : (fun t => if pselect (B t) then 1%:R * (d^+1 / Num.sqrt ((1`!)%:R : R)) *
     ((1-t)^+0*g (point z t)) else 0) = (fun t => H z t).
    by apply: funext=> t; exact: (congr1 (fun F : E*T -> R => F (z,t)) eJoint).
  by rewrite e in hI.
have hEach z : exists c, A z -> I nu (fun t => H z t) c.
  case: (pselect (A z))=> hz.
  - have [c hc] := hVert0 z hz; by exists c.
  by exists 0.
have [rem hRem] := choice hEach.
have hPos (p0 : (E*T)%type) : 0 <= hJoint p0.
  case: (pselect (B p0.2))=> ht; last exact: lexx.
  exact: (mulr_ge0 (ltW hd) (hNonnegative (point p0.1 p0.2))).
have hVert : measure_almost_everywhere mu [set z | I nu (fun t => hJoint (z,t)) (rem z)].
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hLeb A))=> z hz.
  exact: hRem z hz.
have hHoriz : measure_almost_everywhere nu [set t | exists a : \bar R,
    is_measure_integral mu (real_total_integrand (fun z => hJoint (z,t))) a /\ (a <= (C*real_power (1-t) (-m%:R/p))%:E)%E].
  apply: (@measure_almost_everywhere_mono R R nu hn _ _ _
    (@measure_restrict_almost_everywhere_set R R L1 hL1 B))=> t ht.
  have /andP[_ ht1] := ht.
  have ht0 : 0 < 1-t by rewrite subr_gt0.
  have [a [ha hA]] := @giusti_3_8_dilated_ball_holder R m p hp x d (1-t) g hd ht0 hg.
  have eB : [set y : E | NX (y-x)<d] = A.
    by apply/seteqP; split=> z; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
  rewrite eB in ha.
  have eF : (fun z => g (x+(1-t)*:(z-x))) = (fun z : E => g (point z t)).
    by apply: funext=> z; rewrite giusti_3_8_centered_dilation.
  rewrite eF in ha.
  have hI := @real_total_integral_scale R E mu hm _ a d ha.
  exists (d*a)%:E; split.
  - have e : (fun z => hJoint (z,t)) = (fun z => d*g (point z t)).
      apply: funext=> z.
      by case: (pselect (B t))=> // hNot; exact: False_rect _ (hNot ht).
    by rewrite e.
  rewrite lee_fin -mulrA.
  exact: (@ler_wpM2l R d (ltW hd) _ _ (le_trans (ler_norm a) hA)).
have hp0 : 0 < p := lt_trans ltr01 hp.
have hq0 : 0 < 1-m%:R/p by rewrite subr_gt0 ltr_pdivrMr // mul1r.
have e : (1-m%:R/p)-1 = -m%:R/p by ring.
have ht := @sobolev_taylor_scaled_time_integral R (1-m%:R/p) C hq0.
rewrite e in ht.
have [b [hb hBound]] := @sobolev_taylor_remainder_fubini_bound R E T mu nu hm hn hJoint rem
  (fun t => C*real_power (1-t) (-m%:R/p)) (C/(1-m%:R/p)) hPos hJointMeas hVert hHoriz ht.
by exists rem,b.
Qed.
End SobolevMorreyIntegratedGradient.
