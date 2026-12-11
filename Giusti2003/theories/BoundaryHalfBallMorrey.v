(** Giusti (2003), section 3.4, Theorem 3.11. The reflected
    W^{1,p} field has the continuous representative supplied by
    Morrey's estimate, with the norm of the original gradient
    multiplied by the reflection factor from Lemma 3.4. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  EuclideanBallVolume InnerNorm InnerMetric NormDifferentialUP NormClassOneUP FiniteCoordinates
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  RestrictedApproximateTangent TotalScalarLpUP TotalScalarLpFiniteSeminorm RealPower.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryReflectionGeometry BoundaryReflectionLipschitzWeak BoundaryReflectionGradient
  SobolevRoundMorrey BoundaryHalfBallEmbedding.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHalfBallMorrey.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation B t := [set x : E | NX x < t].
Local Notation U t := [set x : E | NX x < t /\ 0 < x ord0].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hM W := (measure_restrict_is_measure hm W).
Local Notation hU t ht := (@giusti_3_4_open_upper_interior R n t ht).
Local Notation fold := (@giusti_3_4_flat_fold R n).
Local Notation Z w := (fun i => @giusti_3_4_reflected_partial R n i (w i)).
Local Notation W w := (fun x : X => ([ffun i => w i x] : X)).
Local Notation len F := (fun x : X => NX (F x)).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Variables (s r p : R).
Hypotheses (hs : 0 < s) (hsr : s < r) (hp : m%:R < p).
Local Notation gam := (1-m%:R / p).
Local Notation C := ((2:R)^+m.+1*real_power omega (-p^-1) / gam).
Local Notation L W f := (total_scalar_lp (mu W) p%:E f).
Local Notation N W f := (finite_total_scalar_lp_norm (mu W) p%:E f).
Local Notation AE W P := (measure_almost_everywhere (mu W) P).

Theorem giusti_3_11_half_ball_morrey :
  exists c0 c1 : R, 0 <= c0 /\ 0 <= c1 /\
  forall (u : X -> R) (w : 'I_m -> X -> R) b,
    L (U r) u -> N (U r) u <= b ->
    (forall i, L (U r) (w i) /\ N (U r) (w i) <= b /\
      has_weak_derivative (hU r (lt_trans hs hsr)) (gt_one_coordinate_multiindex i) u (w i)) ->
    exists v : X -> R^o, AE (U s) [set x : E | v x=u x] /\
      norm_class_zero NX NS setT v /\ (forall x, `|v x| <= c0*b) /\
      (forall x y, `|v x-v y| <= (c1*b)*real_power (NX (x-y)) gam).
Proof.
have hp1 : 1 < p by apply: le_lt_trans _ hp; rewrite ler1n.
have hGa : 0 < gam by rewrite subr_gt0 ltr_pdivrMr ?mul1r //; exact: lt_trans ltr01 hp1.
have hC : 0 <= C := divr_ge0 (mulr_ge0 (exprn_ge0 _ (ler0n R 2)) (real_power_nonnegative _ _)) (ltW hGa).
have hScale : 0 <= real_power 2 p^-1 := real_power_nonnegative _ _.
have [d [hd hE]] := @giusti_3_10_round_morrey R n s r (ltW hs) hsr.
pose c1 := C*real_power 2 p^-1*(m%:R+d).
pose c0 := c1*real_power (s+r) gam.
have hc1 : 0 <= c1 := mulr_ge0 (mulr_ge0 hC hScale) (addr_ge0 (ler0n R m) hd).
have hc0 : 0 <= c0 := mulr_ge0 hc1 (real_power_nonnegative _ _).
exists c0,c1; split=> //; split=> // u w b hu huB hw.
have [hv [hZ [eV [hW eW]]]] := @giusti_3_4_reflection_gradient R n r p (lt_trans hs hsr) hp1
  u w hu (fun i => conj (hw i).1 (hw i).2.2).
pose v0 x := u (fold x).
have [v [hvAE [hvC [hvB hvH]]]] := @hE p hp v0 (Z w) hv hZ.
have hGradB : N (U r) (len (W w)) <= m%:R*b.
  apply: (@giusti_3_11_gradient_length_uniform_bound R E m (mu (U r)) (hM (U r)) p (ltW hp1))=> i.
  have e : (fun x : E => W w x i)=w i by apply: funext=> x; rewrite ffunE.
  by rewrite e; exact: (conj (hw i).1 (hw i).2.1).
have hG := @ler_wpM2l R _ hScale _ _ hGradB.
have hU0 := @ler_wpM2l R _ hScale _ _ huB.
have hU1 := @ler_wpM2l R _ hd _ _ hU0.
have hTop := @ler_wpM2l R C hC _ _ (lerD hG hU1).
have e : C*(real_power 2 p^-1*(m%:R*b)+d*(real_power 2 p^-1*b))=c1*b.
  by rewrite /c1; ring.
rewrite e in hTop.
have hB0 : C*(N (B r) (len (W (Z w)))+d*N (B r) v0) <= c1*b.
  by rewrite eV eW.
have hAR := @measure_restrict_almost_everywhere R E (mu (B s)) (hM (B s)) (U s) _ hvAE.
have eSet : B s `&` U s = U s.
  apply/seteqP; split=> x; first by move=> [_ h].
  by move=> [hx hx0]; split=> //; split.
rewrite measure_restrict_intersection eSet in hAR.
have hAs := @measure_restrict_almost_everywhere_set R E Leb hm (U s).
have hBoth := @measure_almost_everywhere_and R E (mu (U s)) (hM (U s)) _ _ hAR hAs.
exists v; split.
- apply: (@measure_almost_everywhere_mono R E (mu (U s)) (hM (U s)) _ _ _ hBoth).
  move=> x [hx [_ hx0]].
  transitivity (v0 x); first exact: hx.
  by rewrite /v0 /giusti_3_4_flat_fold (lt_gtF hx0).
split=> //; split.
- move=> x; apply: le_trans (hvB x) _.
  have h := @ler_wpM2r R _ (@real_power_nonnegative R (s+r) gam) _ _ hB0.
  have e0 : c1*b*real_power (s+r) gam=c0*b by rewrite /c0; ring.
  by rewrite e0 in h.
move=> x y; apply: le_trans (hvH x y) _.
exact: (@ler_wpM2r R _ (@real_power_nonnegative R (NX (x-y)) gam) _ _ hB0).
Qed.
End BoundaryHalfBallMorrey.
