(** Gilbarg and Trudinger (2001), (7.45), p. 164.
    Let the strictly interior balls increase to the original ball,
    including convergence of the signed means and the centered norm. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness EuclideanLebesgueDimensions InnerNormedTopology EuclideanBallVolume
  EllipticInwardBalls MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  RestrictedApproximateTangent AdmissibleDeformationRectifiableRestriction
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralGraphEquivalence MeasureSubsetIntegral RestrictedIntegralIdentity
  SummableRealFunctionUP SummableRealArithmetic FiniteMeasureBoundedNorm TotalLoneSummability
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP
  ExtendedRealOrderLimit StieltjesSegmentIdentity.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  PotentialMorreyMollification SobolevLonePassage PotentialLpHolder SobolevGradientLength PotentialMeanPoincareWeakLone.
From GT2001 Require Import PoincareInteriorIntegralLimit.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakBallLone.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable c : T.
Local Notation B r := [set x : T | NX (x-c) < r].
Local Notation hB r := (@gt_ball_norm_domain_interior R m c r).
Local Notation mu r := (measure_restrict Leb (B r)).
Local Notation hm r := (measure_restrict_is_measure hLeb (B r)).
Local Notation L r p := (total_scalar_lp (mu r) p%:E).
Local Notation N r p := (finite_total_scalar_lp_norm (mu r) p%:E).
Local Notation Int r f a := (is_measure_integral (mu r) (real_total_integrand f) a%:E).
Local Notation mass r := (@euclidean_unit_ball_volume R m * r^+m).

Theorem gt_7_45_weak_ball_mean_poincare_lone (r : R) (f : X -> R) (w : 'I_m -> X -> R) :
  (0 < m)%N -> 0 < r -> L r (2:R) f ->
  (forall j, L r (2:R) (w j) /\ has_weak_derivative (hB r) (gt_one_coordinate_multiindex j) f (w j)) ->
  let W x := NX ([ffun j => w j x] : X) in
  exists a : R, Int r f a /\ L r (1:R) (fun x => f x-a/mass r) /\ L r (1:R) W /\
    N r (1:R) (fun x => f x-a/mass r) <= (2:R)^+m*r*N r (1:R) W.
Proof.
move=> hm0 hr hf hw W.
have hVol t : 0 < t -> 0 < mass t /\ mu t setT=(mass t)%:E.
  move=> ht; split.
  - rewrite mulr_gt0 ?exprn_gt0 //; exact: (euclidean_unit_ball_volumeE R m).2.
  rewrite /measure_restrict setIT.
  have e : B t = [set z : T | `|z-c| < t] by apply/seteqP; split=> z /=; rewrite inner_norm_topologyE.
  by rewrite e euclidean_ball_measure.
have [hrV hVM] := hVol r hr.
have hW2 : L r (2:R) W.
  apply: (@gt_sobolev_gradient_length_lp R T m (mu r) (hm r) 2 (ler1n R 2))=> j.
  have e : (fun x : T => [ffun l => w l x] j) = w j by apply: funext=> x; rewrite ffunE.
  by rewrite e; exact: (hw j).1.
have embed q : L r (2:R) q -> L r (1:R) q.
  exact: (@gt_7_5_finite_mass_lone R T (mu r) (hm r) 2 (ltr1n R 2) (mass r) q (ltW hrV) hVM).
have hf1 := embed f hf.
have hW1 := embed W hW2.
have [a hA] := @total_lone_summable_real R T (mu r) (hm r) f hf1.
pose P := a/mass r.
pose g x := f x-P.
have constant t b: 0 < t -> Int t (fun _ : T => b) (b*mass t).
  move=> ht; have [_ hMeas] := hVol t ht.
  apply: (measure_integral_graph_equivalent _ (@finite_measure_constant_integral R T (mu t) (hm t) (mass t) b hMeas))=> x z.
  by rewrite real_total_integrand_graph.
have hC := constant r P hr.
have hg : summable_real_functions (mu r) g.
  exists (a-P*mass r); exact: (@real_total_integral_subtract R T (mu r) (hm r) f (fun _ => P) _ _ hA hC).
have hg1 := @summable_real_total_lone R T (mu r) (hm r) g hg.
have [M hM] := @summable_real_absolute R T (mu r) (hm r) g hg.
have hAbs t q v : L t (1:R) q -> Int t (fun x => `|q x|) v -> N t (1:R) q=v.
  move=> hq hI.
  have e := @total_lone_norm_from_absolute_integral R T (mu t) (hm t) q v hq.2.1 hI.
  exact: EFin_inj (etrans (@finite_total_scalar_lp_norm_exact R T (mu t) (hm t) (1:R)%:E q hq) e).
have hMnorm := hAbs r g M hg1 hM.
exists a; split; first exact hA.
split; first exact hg1.
split; first exact hW1.
rewrite -/g hMnorm.
have hr2 : 0 < r/2 by rewrite divr_gt0 ?ltr0n.
have [d [hd [_ hSmall]]] := @elliptic_positive_radii_decrease R (r/2) hr2.
pose s i := r-d i.
have hs i : 0 < s i < r.
  have [h0 h1] := andP (hd i).
  apply/andP; split; rewrite /s; lra.
have hSub i : B (s i) `<=` B r by move=> x hx; exact: lt_trans hx (andP (hs i)).2.
have hM0 i := @gt_ball_lebesgue_measurable R m c (s i).
have hMeas i := @measure_restrict_measurable R T Leb (B r) (B (s i)) (hM0 i).
have hR i : measure_restrict (mu r) (B (s i))=mu (s i).
  rewrite measure_restrict_intersection.
  congr (measure_restrict Leb _); apply/seteqP; split=> x hx; first exact hx.2.
  exact (conj (hSub i x hx) hx).
have hCov : measure_almost_everywhere (mu r) [set x : T | exists K, forall i, (K <= i)%N -> B (s i) x].
  apply: (@measure_almost_everywhere_mono R T (mu r) (hm r) _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hLeb (B r)))=> x hx.
  have hGap : 0 < r-NX (x-c) by rewrite subr_gt0.
  have [K hK] := hSmall _ hGap.
  exists K=> i hi.
  have hd0 := hK i hi.
  change (NX (x-c) < s i); rewrite /s; lra.
have innerLim q v : Int r q v -> exists b : nat -> R,
    (forall i, Int (s i) q (b i)) /\ extended_order_limit (fun i => (b i)%:E) v%:E.
  move=> hI.
  have [b [hb hlim]] := @gt_7_45_inner_integrals_converge R T (mu r) (hm r)
    (fun i => B (s i)) q v hMeas hCov hI.
  exists b; split; last exact hlim.
  move=> i; rewrite -(hR i).
  exact: (@restricted_integral_zero_extension_iff R T (mu r) (hm r) (B (s i)) _ _ (hMeas i)).2 (hb i).
have [aa [haa hAlla]] := innerLim f a hA.
have [ee [hee hAlle]] := innerLim (fun x => `|g x|) M hM.
have [vv [hvv hAllv]] := innerLim (fun _ : T => 1) (mass r) ltac:(by move: (constant r (1:R) hr); rewrite mul1r).
have eV i : vv i=mass (s i).
  have h := constant (s i) 1 (andP (hs i)).1.
  rewrite mul1r in h.
  exact: EFin_inj (measure_integral_unique (hvv i) h).
have eVs : vv = fun i => mass (s i) by apply: funext=> i; exact: eV.
rewrite eVs in hAllv.
have hEst i : L (s i) (1:R) (fun x => f x-aa i/mass (s i)) /\
  N (s i) (1:R) (fun x => f x-aa i/mass (s i)) <= (2:R)^+m*r*N r (1:R) W.
  have [b [hb [hL [hG hP]]]] := @gt_7_45_weak_interior_ball_mean_poincare_lone R m c (s i) r f w hm0 (hs i) hf hw.
  have eb : b=aa i := EFin_inj (measure_integral_unique hb (haa i)).
  rewrite eb in hL hP; split; first exact hL.
  have hWres := (@gt_ball_lp_restriction R m c 1 (s i) r W (lexx _) (ltW (andP (hs i)).2) hW1).2.
  have hWn : 0 <= N r (1:R) W := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws (hm r) _) hW1.
  have h2 : (0:R) <= (2:R)^+m := exprn_ge0 _ (ler0n R 2).
  have hProd := ler_pM (ltW (andP (hs i)).1)
    (function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws (hm (s i)) _) hG)
    (ltW (andP (hs i)).2) hWres.
  have h := ler_wpM2l h2 hProd.
  rewrite !mulrA in h.
  exact (le_trans hP h).
have hClose i : ee i <= (2:R)^+m*r*N r (1:R) W + `|aa i-a| + `|P|*`|mass (s i)-mass r|.
  have hsi := (andP (hs i)).1.
  have hVolI := (hVol (s i) hsi).1.
  have hG := (@gt_ball_lp_restriction R m c 1 (s i) r g (lexx _) (ltW (andP (hs i)).2) hg1).1.
  rewrite -(hAbs (s i) g (ee i) hG (hee i)).
  pose P' := aa i/mass (s i).
  have hErr := constant (s i) (P'-P) hsi.
  have hErrLp : L (s i) (1:R) (fun _ : T => P'-P).
    apply: (@summable_real_total_lone R T (mu (s i)) (hm (s i))).
    by exists ((P'-P)*mass (s i)).
  have hE := hAbs (s i) (fun _ : T => P'-P) (`|P'-P|*mass (s i)) hErrLp (constant (s i) `|P'-P| hsi).
  have hTri := function_seminorm_triangle (finite_total_scalar_lp_norm_laws (hm (s i)) (1:R)%:E)
    (hEst i).1 hErrLp.
  have ef : (fun x : T => (f x-aa i/mass (s i))+(P'-P))=g by apply: funext=> x; rewrite /g /P'; ring.
  rewrite ef hE in hTri.
  apply: le_trans hTri _.
  have hX : `|P'-P|*mass (s i) <= `|aa i-a|+`|P|*`|mass (s i)-mass r|.
    have eNorm : `|P'-P|*mass (s i) = `|(P'-P)*mass (s i)|.
      by rewrite normrM (ger0_norm (ltW hVolI)).
    have et : (P'-P)*mass (s i) = (aa i-a)-P*(mass (s i)-mass r).
      rewrite /P' mulrBl divfK ?gt_eqF //.
      have eP : P*mass r=a by rewrite /P divfK ?gt_eqF.
      by rewrite mulrBr -eP; ring.
    rewrite eNorm et -normrM; exact (ler_normB (aa i-a) (P*(mass (s i)-mass r))).
  have h := lerD (hEst i).2 hX.
  by rewrite addrA in h.
apply/ler_addgt0Pr=> delta hdelta.
have hDelta : 0 < delta/(3*(1+`|P|)) by rewrite divr_gt0 ?mulr_gt0 ?ltr0n ?ltr_wpDr ?ltr01 ?normr_ge0.
pose d0 := delta/(3*(1+`|P|)).
have [i hi] := @order_limit_real R aa a d0 hAlla hDelta.
have [j hj] := @order_limit_real R ee M d0 hAlle hDelta.
have [l hl] := @order_limit_real R (fun i => mass (s i)) (mass r) d0 hAllv hDelta.
pose b := maxn (maxn i j) l.
have ha0 := hi b (leq_trans (leq_maxl i j) (leq_maxl _ _)).
have he0 := hj b (leq_trans (leq_maxr i j) (leq_maxl _ _)).
have hv0 := hl b (leq_maxr _ _).
have hh := hClose b.
have hP0 := normr_ge0 P.
have hE : 3*(1+`|P|)*d0=delta by rewrite /d0 mulrC divfK ?mulr_neq0 ?pnatr_eq0 ?gt_eqF ?ltr_wpDr ?ltr01.
have hMle : M <= ee b+d0.
  move: he0; rewrite ltr_norml=> /andP[hLo _]; lra.
have hvProd := ler_wpM2l hP0 (ltW hv0).
have hSum : d0+d0+`|P|*d0 <= delta.
  have hd0 : 0 <= d0 := ltW hDelta.
  have hLarge : 0 <= (1+2*`|P|)*d0 by rewrite mulr_ge0 // addr_ge0 ?ler01 ?mulr_ge0 ?ler0n.
  rewrite -hE; lra.
change (is_true (M <= (2:R)^+m*r*N r (1:R) W + delta)).
lra.
Qed.
End WeakBallLone.
