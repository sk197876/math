(** Federer (1969), 5.2.7, p. 542: when one kernel differentiation
    is permitted, its norm integral near zero is little-o of the radius. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness RealNormUP NormMetric NormClassOneUP RealPower RealPowerSuccessor
  RealPowerExponentOrder EuclideanLebesgueDimensions EuclideanBallVolume
  EuclideanDistributionMeasureContext EuclideanNormClosedBalls MetricClosedBalls TopologicalBorel
  MeasureUP MeasureIntegralUP SummableRealFunctionUP EssentialHomogeneityUP
  EssentialKernelUnitBounds EssentialKernelLocalIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section KernelFirstOrderSmallBall.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation T := (real_norm_metric_space hN).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation ball := (fun r=>@metric_closed_ball R T 0 r).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Variable K : X -> V.
Local Notation punctured := (fun x:X=>is_true (x!=0)).

(** Source for [essential_kernel_norm_integral_little_o_radius]:
    Federer 5.2.7, p. 542, the degree threshold for differentiating
    the kernel once. Raising the degree of the radial integral above
    one makes the contribution of a cutoff derivative tend to zero. *)
Theorem essential_kernel_norm_integral_little_o_radius degree (epsilon:R) :
  (0<m)%N -> 1<m%:R+degree -> 0<epsilon ->
  norm_class_zero N NV punctured K ->
  @is_essentially_homogeneous_kernel R X V N degree K ->
  exists d:R, 0<d /\ forall r, 0<r -> r<=d ->
    exists a:R, is_measure_integral mu (real_total_integrand
      (fun x=>if pselect (ball r x) then NV (K x) else 0)) a%:E /\ a<=epsilon*r.
Proof.
move=>hDim hDegree hEpsilon hC [P [Q [hP [hQ hK]]]].
have [a [b [ha [hb [hPBound hQBound]]]]] :=
  @essentially_homogeneous_kernel_bounded_unit_profiles R m V NV hNV degree K P Q hC hP hK.
pose eta := (m%:R+degree-1)/2.
have hEta : 0<eta by rewrite /eta; lra.
pose p := m%:R+(degree-eta).
have hp : 1<p by rewrite /p /eta; lra.
have hp0 : 0<p by lra.
pose k := m%:R*euclidean_unit_ball_volume R m.
have hk : 0<=k := mulr_ge0 (ler0n _ _) (ltW (@euclidean_unit_ball_volumeE R m).2).
pose v q := k*(m%:R+q)^-1.
have hv q : 0<m%:R+q -> 0<=v q by move=>hq; rewrite /v mulr_ge0 // invr_ge0; exact: ltW hq.
have hLow : 0<=v (degree-eta) := hv _ hp0.
have hMid : 0<=v degree by apply: hv; lra.
have hHigh : 0<=v (degree+eta) by apply: hv; lra.
pose B := (a/eta)*(v (degree-eta)+v (degree+eta))+b*v degree.
have hae : 0<=a/eta := divr_ge0 ha (ltW hEta).
have hB : 0<=B := addr_ge0 (mulr_ge0 hae (addr_ge0 hLow hHigh)) (mulr_ge0 hb hMid).
have hB1 : 0<B+1 by lra.
pose nu := p-1.
have hNu : 0<nu by rewrite /nu; lra.
pose c := epsilon/(B+1).
have hc : 0<c by rewrite /c divr_gt0.
pose t := real_power c nu^-1.
have ht : 0<t := @real_power_strictly_positive R c nu^-1 hc.
have htPower : real_power t nu=c.
  have hInv : 0<nu^-1 by rewrite invr_gt0.
  have h := @real_power_root_cancel R c nu^-1 (ltW hc) hInv.
  by rewrite invrK in h.
pose d := Num.min 1 t.
exists d; split; first by rewrite /d lt_min ltr01 ht.
move=>r hr hrd.
have hr1 : r<=1 by apply: (le_trans hrd); rewrite /d ge_min lexx.
have hrt : r<=t by apply: (le_trans hrd); rewrite /d ge_min lexx orbT.
have hBorel := @euclidean_distribution_measure_borel R m (ball r)
  (closed_borel_set (@metric_closed_ball_closed R T 0 r)).
have hRadius x : ball r x -> N x<=r.
  rewrite (@euclidean_norm_closed_ballE R m 0 r).
  change (is_true (N (x-0)<=r) -> is_true (N x<=r)).
  by rewrite subr0.
have [z [hz hBound]] := @essential_kernel_bounded_restriction_norm_integral R m V NV hNV degree K
  (ball r) P Q r eta a b hDim hEta hp0 hr hBorel hRadius hC hP hQ hK ha hb hPBound hQBound.
exists z; split; first exact hz.
pose J q := k*((m%:R+q)^-1*real_power r (m%:R+q)).
change (is_true (z<=(a/eta)*(J (degree-eta)+J (degree+eta))+b*J degree)) in hBound.
have hJ q : p<=m%:R+q -> J q<=v q*real_power r p.
  move=>hq; have h0 := lt_le_trans hp0 hq.
  have hR := @real_power_exponent_order_below_one R r p (m%:R+q) (ltW hr) hr1 hp0 hq.
  have hAssoc : J q=v q*real_power r (m%:R+q) by rewrite /J /v; ring.
  have hVq : 0<=v q := hv q h0.
  have hProduct : v q*real_power r (m%:R+q)<=v q*real_power r p := ler_wpM2l hVq hR.
  rewrite hAssoc; exact hProduct.
have hJ0 := hJ (degree-eta) (lexx p).
have hMinus : degree-eta<=degree by rewrite lerBlDr lerDl; exact: ltW hEta.
have hPlus : degree<=degree+eta by rewrite lerDl; exact: ltW hEta.
have hJ1 : J (degree+eta)<=v (degree+eta)*real_power r p.
  apply: hJ; rewrite /p lerD2l; exact: le_trans hMinus hPlus.
have hJ2 : J degree<=v degree*real_power r p.
  by apply: hJ; rewrite /p lerD2l.
have hEstimate := lerD (ler_wpM2l hae (lerD hJ0 hJ1)) (ler_wpM2l hb hJ2).
have hEq : (a/eta)*(v (degree-eta)*real_power r p+v (degree+eta)*real_power r p)
    +b*(v degree*real_power r p)=B*real_power r p by rewrite /B; ring.
rewrite hEq in hEstimate.
apply: le_trans (le_trans hBound hEstimate) _.
have hRpn : real_power r p=r*real_power r nu.
  have hE : p = 1+nu by rewrite /nu [1+(p-1)]addrC subrK.
  rewrite {1}hE real_power_add_exponents_positive // real_power_one_exponent //; exact: ltW hr.
have hSize := @real_power_monotone R r t nu (ltW hr) hrt hNu.
rewrite htPower in hSize.
rewrite hRpn.
apply: le_trans (ler_wpM2l hB (ler_wpM2l (ltW hr) hSize)) _.
have hCeq : c*(B+1)=epsilon by rewrite /c divfK ?gt_eqF.
have hScaled : B*c<=epsilon.
  by rewrite -hCeq mulrDr mulr1 [B*c]mulrC lerDl; exact: ltW hc.
have -> : B*(r*c)=(B*c)*r by ring.
have hResult : (B*c)*r<=epsilon*r := ler_wpM2r (ltW hr) hScaled.
exact hResult.
Qed.
End KernelFirstOrderSmallBall.
