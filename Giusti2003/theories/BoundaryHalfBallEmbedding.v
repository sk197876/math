(** Giusti (2003), section 3.4, Theorems 3.10 and 3.11. On the
    flat chart, reflection followed by the interior Sobolev estimate
    raises the exponent on a smaller concentric half-ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  InnerNorm InnerMetric NormDifferentialUP FiniteCoordinates MeasureUP MeasureRestriction
  TotalScalarLpUP TotalScalarCutoff TotalScalarLpClosure TotalScalarLpFiniteSeminorm RealPower.
From GT2001 Require Import SobolevGradientLength WeakDerivative SobolevTraceGradientApproximation
  MollificationLpRestriction.
From Giusti2003 Require Import BoundaryRoundPatchMeasure SobolevCriticalExponents.
From Giusti2003 Require Import BoundaryReflectionGeometry BoundaryReflectionLipschitzWeak BoundaryReflectionGradient
  BoundaryMollificationRestriction SobolevRoundExponentGain.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section SobolevGradientUniformBound.
Variables (R : realType) (E : choiceType) (m : nat).
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Variable p : R.
Hypothesis hp : 1 <= p.
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation L f := (total_scalar_lp mu p%:E f).
Local Notation N f := (finite_total_scalar_lp_norm mu p%:E f).

Lemma giusti_3_11_gradient_length_uniform_bound (F : E -> X) b :
  (forall i, L (fun x => F x i) /\ N (fun x => F x i) <= b) ->
  N (fun x => NX (F x)) <= m%:R*b.
Proof.
move=> hb.
have hZero i : L (fun _ : E => (0:X) i).
  have e : (fun _ : E => (0:X) i)=(fun _ => (0:R)) by apply: funext=> x; rewrite ffunE.
  rewrite e; exact: (@total_scalar_lp_zero R E mu hm p%:E ltac:(by rewrite lee_fin)).
have h := @gt_sobolev_gradient_length_difference R E m mu hm p hp F (fun _ => 0)
  (fun i => (hb i).1) hZero.
have e : (fun x : E => NX (F x)-NX (0:X))=(fun x => NX (F x)).
  by apply: funext=> x; rewrite inner_norm0 subr0.
rewrite e in h; apply: le_trans h _.
have eS : (\sum_(i : 'I_m) b)=m%:R*b by rewrite sumr_const card_ord mulr_natl.
rewrite -eS; apply: ler_sum=> i _.
have e0 : (fun x : E => F x i-(0:X) i)=(fun x => F x i)
  by apply: funext=> x; rewrite ffunE subr0.
by rewrite e0; exact: (hb i).2.
Qed.
End SobolevGradientUniformBound.

Section BoundaryHalfBallEmbedding.
Variables (R : realType) (n : nat).
Local Notation m := (n.+2).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation B t := [set x : E | NX x < t].
Local Notation U t := [set x : E | NX x < t /\ 0 < x ord0].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hM W := (measure_restrict_is_measure hm W).
Local Notation hB t := (@giusti_10_3_round_patch_measurable R n.+1 t).
Local Notation hU t ht := (@giusti_3_4_open_upper_interior R n.+1 t ht).
Local Notation fold := (@giusti_3_4_flat_fold R n.+1).
Local Notation Z w := (fun i => @giusti_3_4_reflected_partial R n.+1 i (w i)).
Local Notation W w := (fun x : X => ([ffun i => w i x] : X)).
Local Notation len F := (fun x : X => NX (F x)).
Variables (s r p : R).
Hypotheses (hs : 0 < s) (hsr : s < r) (hp : 1 < p) (hpm : p < m%:R).
Local Notation q := ((m%:R : R) * p / (m%:R-p)).
Local Notation C := ((m%:R : R) * (p-1) / (m%:R-p)+1).
Local Notation L t W f := (total_scalar_lp (mu W) t%:E f).
Local Notation N t W f := (finite_total_scalar_lp_norm (mu W) t%:E f).

Theorem giusti_3_11_half_ball_subcritical :
  exists c : R, 0 <= c /\ forall (u : X -> R) (w : 'I_m -> X -> R) b,
    L p (U r) u -> N p (U r) u <= b ->
    (forall i, L p (U r) (w i) /\ N p (U r) (w i) <= b /\
      has_weak_derivative (hU r (lt_trans hs hsr)) (gt_one_coordinate_multiindex i) u (w i)) ->
    L q (U s) u /\ N q (U s) u <= c*b.
Proof.
have [hr0 _] := @giusti_3_7_critical_exponents R m p hp hpm.
have hC : 0 <= C := addr_ge0 (ltW hr0) ler01.
have hScale : 0 <= real_power 2 p^-1 := real_power_nonnegative _ _.
have hp0 : 0 < p := lt_trans ltr01 hp.
have hq : 1 <= q.
  have hd0 : 0 < (m%:R-p : R) by rewrite subr_gt0.
  apply: le_trans (ltW hp) _.
  rewrite ler_pdivlMr // -mulrC (ler_pM2r hp0).
  have e : (m%:R : R)-(m%:R-p)=p by ring.
  by rewrite -subr_ge0 e; exact: ltW hp0.
have [d [hd hE]] := @giusti_3_10_round_subcritical R n s r hsr.
pose c := C*real_power 2 p^-1*(m%:R+d).
have hc : 0 <= c.
  exact: (mulr_ge0 (mulr_ge0 hC hScale) (addr_ge0 (ler0n R m) hd)).
exists c; split=> // u w b hu huB hw.
have [hv [hZ [eV [hW eW]]]] := @giusti_3_4_reflection_gradient R n.+1 r p
  (lt_trans hs hsr) hp u w hu (fun i => conj (hw i).1 (hw i).2.2).
pose v x := u (fold x).
have [hL hLB] := @hE p hp hpm v (Z w) hv hZ.
have hSM : measure_measurable Leb (U s).
  have eS : [set x : E | 0 < @coordinate_head R n.+1 x] `&` B s = U s
    by apply/seteqP; split=> x [hx hy]; split.
  by rewrite -eS; exact: (@giusti_10_3_round_half_patch_measure R n.+1 s hs).2.1.
have [hCut eCut] := @gt_7_2_zero_extension_lp_isometry R E Leb hm q hq (B s) (hB s) _ hL.
have hOn x : U s x -> @total_scalar_cutoff R E (B s) v x=u x.
  move=> [hx hx0].
  rewrite (@total_scalar_cutoff_on R E (B s) v x hx) /v /giusti_3_4_flat_fold.
  by rewrite (lt_gtF hx0).
have [hUR hB0] := @giusti_3_6_mollification_restriction_bound R E Leb hm q hq (U s) hSM _ _ hCut hOn.
rewrite eCut in hB0.
split=> //; apply: le_trans hB0 (le_trans hLB _).
rewrite eV eW.
have hGradB : N p (U r) (len (W w)) <= m%:R*b.
  apply: (@giusti_3_11_gradient_length_uniform_bound R E m (mu (U r)) (hM (U r)) p (ltW hp))=> i.
  have e : (fun x : E => W w x i)=w i by apply: funext=> x; rewrite ffunE.
  by rewrite e; exact: (conj (hw i).1 (hw i).2.1).
have hG := @ler_wpM2l R _ hScale _ _ hGradB.
have hU0 := @ler_wpM2l R _ hScale _ _ huB.
have hU1 := @ler_wpM2l R _ hd _ _ hU0.
have hTop := @ler_wpM2l R C hC _ _ (lerD hG hU1).
have e : C*(real_power 2 p^-1*(m%:R*b)+d*(real_power 2 p^-1*b))=c*b.
  by rewrite /c; ring.
by rewrite e in hTop.
Qed.
End BoundaryHalfBallEmbedding.
