(** Menne (2013), Theorem 3.2, p. 722. Test the limit of
    the Neumann iteration. The flux correction converges in the
    same quadratic distance as the weak gradients. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom InnerMetric InnerNorm HilbertFormCompactness RealMetricBackground BorelFunctionUP WhitneyFormBridge
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms MeasureUP MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction MeasureIntegralUP MeasureIntegralUniqueness MeasurableFunctionUP
  MeasurableAlmostModification PartialFunctionBasic SummableRealFunctionUP SummableIncreasingLimits.
From Giusti2003 Require Import DirichletDivergenceData BoundarySmoothTestMoments
  BoundaryVolumeLoad BoundaryDivergenceCoefficientFlux.
From Federer Require Import EuclideanRankOneInner FiniteCoordinates HomCompositionDeterminant
  InnerProductUP InnerProductLaws Bilinear MeasureIntegralAlmostEquality SummableRealArithmetic
  RadialHolderExtensionPolar CurrentMapDifferential EllipticTestExtension EllipticWeakEquation
  ExtendedRealOrderLimit RealErrorOrderLimit.
From Menne2013 Require Import NearIdentityFluxDifference.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section UnitBallNearIdentityEquation.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation H := (Hom X (R_n R k)).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation HT := (inner_metric_space hH).
Local Notation T := (inner_metric_space hX).
Local Notation RT := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation B := [set x : T | inner_norm hX (x-(0:T)) < 1].
Local Notation mu := (measure_restrict Leb B).
Local Notation hm := (measure_restrict_is_measure hLeb B).
Local Notation M f := (is_measure_measurable_function mu (partial_function_total (f : T -> HT))).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation op := (@symmetric_operator_norm R H R^o NH GH.1 (fun t : R^o => `|t|) 2).
Local Notation flux := (@giusti_10_42_divergence_flux R m k).
Local Notation P f := (@giusti_10_57_divergence_data R n k (0:T) 1 f).
Local Notation dQ Q := (divergence_gradient Q).
Local Notation Sq f := (fun x : T => (NH (f x))^+2).

Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation d phi := (@current_map_differential R m k B phi).
Local Notation dT phi := (@current_map_differential R m k setT phi).
Local Notation e := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation Lim z := (extended_order_limit (fun i => (z i)%:E) 0).

Theorem menne_3_2_dirichlet_gradient_limit_equation
    (A0 : A) (a : X -> A) (g G : X -> H) (F : nat -> X -> H)
    (b : nat -> R) delta :
  0 <= delta -> (forall x, B x -> (op (A0-a x)%R <= delta%:E)%E) ->
  (forall v w, is_borel_function (fun x : T => (elliptic_form_value (a x) v w : RT))) ->
  (forall v w, elliptic_form_value A0 v w = dot v w) ->
  let load (W : X -> H) x := g x + flux (A0-a x) (W x) in
  forall (Q : forall j, P (load (F j))),
    F 0%N=(fun _=>0) ->
    (forall j, F j.+1 = dQ (Q j)) ->
    (forall j, M (fun x => F j x-G x) /\ Int (Sq (fun x => F j x-G x)) (b j)) ->
    Lim b ->
    forall phi, is_elliptic_system_test B phi ->
    exists v : R, Int (fun x => elliptic_form_value (a x) (G x) (d phi x)) v /\
      Int (fun x => dot (g x) (d phi x)) v.
Proof.
move=> hd hA hB hRef load Q hZero hF hErr hLim phi hPhi.
have [_ [c [hD0 hC0]]] := @giusti_10_3_smooth_test_quadratic_moments R m k B phi hPhi.
have hAE := @measure_restrict_almost_everywhere_set R T Leb hLeb B.
have hSame := (@elliptic_test_restricted_gradient R m k B phi hPhi).1.
have hE : measure_almost_everywhere mu [set x : T | dT phi x = d phi x].
  by apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hAE)=> x hx; exact: hSame.
have hDM : M (d phi).
  apply: (@measurable_function_almost_equal R T HT mu hm _ _ hD0).
  by apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hE)=> x hx; exists (d phi x).
have hc : Int (Sq (d phi)) c.
  apply: (@summable_total_almost_equal_integral R T mu hm _ _ _ hC0).
  by apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hE)=> x hx;
    change ((NH (dT phi x))^+2=(NH (d phi x))^+2); rewrite hx.
have hBase := @hom_rank_one_baseP R X (R_n R k) m k e
  (@coordinate_basisP R m) ey (@coordinate_basisP R k).
pose pair (V : X -> H) x := dot (V x) (d phi x).
have hPair (V : X -> H) a0 : M V -> Int (Sq V) a0 ->
    exists s, Int (pair V) s /\ `|s| <= Num.sqrt a0*Num.sqrt c.
  move=> hV hi.
  exact: (@giusti_10_1_volume_load_of_square_bound R T H dot hH _ _ hBase mu hm
    V (d phi) a0 c c hV hDM hi hc (lexx _)).
have hDifference j : M (fun x => load (F j) x-load G x) /\
    exists d0 : R, Int (Sq (fun x => load (F j) x-load G x)) d0 /\ 0 <= d0 <= delta^+2*b j.
  exact: (@menne_3_2_corrected_load_difference_square R n k B A0 a (F j) G g (b j) delta
    hd hA hB (hErr j).1 (hErr j).2).
have hEach j : exists y z : R,
    Int (pair G) y /\ Int (pair (load G)) z /\
    `|y-z| <= Num.sqrt (b j.+1)*Num.sqrt c + (delta*Num.sqrt (b j))*Num.sqrt c.
  have [s [hs hs0]] := divergence_equation (Q j) hPhi.
  rewrite -(hF j) in hs.
  have [u [hu hU]] := @hPair _ _ (hErr j.+1).1 (hErr j.+1).2.
  have [hM [t [ht hT]]] := hDifference j.
  have [w [hw hW]] := @hPair _ _ hM ht.
  have e V W : (fun x => pair V x-pair (fun y => V y-W y) x) = pair W.
    by apply: funext=> x; rewrite /pair (bilBl (inner_bilinear hH)) subKr.
  exists (s-u),(s-w); split.
  - by have h := real_total_integral_subtract hm hs hu; rewrite e in h.
  split.
  - by have h := real_total_integral_subtract hm hs0 hw; rewrite e in h.
  have et : s-u-(s-w)=w-u by ring.
  rewrite et -normrN opprB.
  have htB : Num.sqrt t <= delta*Num.sqrt (b j).
    have hb0 : 0 <= b j.
      move: (@total_integral_nonnegative R T mu _ (b j)%:E hm (fun x => sqr_ge0 _) (hErr j).2).
      by rewrite lee_fin.
    have hR : 0 <= delta*Num.sqrt (b j) := mulr_ge0 hd (sqrtr_ge0 _).
    by rewrite -(ler_sqr (sqrtr_ge0 _) hR) exprMn !sqr_sqrtr ?hb0 ?(andP hT).1 //; exact: (andP hT).2.
  have hW' := le_trans hW (@ler_wpM2r R _ (sqrtr_ge0 _) _ _ htB).
  exact: le_trans (ler_normB u w) (lerD hU hW').
have [v [z [hv [hz _]]]] := hEach 0%N.
have hb i : 0 <= b i.
  move: (@total_integral_nonnegative R T mu _ (b i)%:E hm (fun x => sqr_ge0 _) (hErr i).2).
  by rewrite lee_fin.
have hV0 : `|v-z| <= 0.
  apply/ler_addgt0Pr=> u hu; rewrite add0r.
  pose h := u/(1+(1+delta)*Num.sqrt c).
  have hDen : 0 < 1+(1+delta)*Num.sqrt c by rewrite ltr_wpDr ?ltr01 ?mulr_ge0 ?addr_ge0 ?ler01 ?sqrtr_ge0.
  have hh : 0 < h by rewrite /h divr_gt0.
  have [j hj] := @extended_finite_order_limit_error R b 0 (h^+2) hLim (exprn_gt0 _ hh).
  have hRoot l : (j <= l)%N -> Num.sqrt (b l) <= h.
    move=> hl; have hX0 := hj l hl.
    rewrite subr0 (ger0_norm (hb l)) in hX0.
    rewrite -(ler_sqr (sqrtr_ge0 _) (ltW hh)) (sqr_sqrtr (hb l)).
    exact: ltW hX0.
  have [y [w [hy [hw hhW]]]] := hEach j.
  have ey0 : v=y := EFin_inj (measure_integral_unique hv hy).
  have ew0 : z=w := EFin_inj (measure_integral_unique hz hw).
  rewrite -ey0 -ew0 in hhW.
  apply: le_trans hhW _.
  have hh1 := hRoot j.+1 (leqnSn j).
  have hh0 := hRoot j (leqnn j).
  have hBound : Num.sqrt (b j.+1)*Num.sqrt c+(delta*Num.sqrt (b j))*Num.sqrt c
      <= h*Num.sqrt c+(delta*h)*Num.sqrt c :=
    lerD (@ler_wpM2r R _ (sqrtr_ge0 _) _ _ hh1)
      (@ler_wpM2r R _ (sqrtr_ge0 _) _ _ (@ler_wpM2l R delta hd _ _ hh0)).
  apply: le_trans hBound _.
  have eu : (1+(1+delta)*Num.sqrt c)*h = u by rewrite /h mulrC divfK ?gt_eqF.
  have eS : h*Num.sqrt c+(delta*h)*Num.sqrt c+h=(1+(1+delta)*Num.sqrt c)*h by ring.
  rewrite -eu -eS.
  exact: ler_wpDr (ltW hh) (lexx _).
have eV : v=z.
  by apply/subr0_eq; apply/eqP; rewrite -normr_eq0 eq_le hV0 normr_ge0.
have hId : Int (fun x => elliptic_form_value (a x) (G x) (d phi x)-dot (g x) (d phi x)) 0.
  have h := real_total_integral_subtract hm hv hz.
  have e0 : (fun x => pair G x-pair (load G) x) =
      fun x => elliptic_form_value (a x) (G x) (d phi x)-dot (g x) (d phi x).
    apply: funext=> x.
    rewrite /pair /load (bilDl (inner_bilinear hH)) giusti_10_42_divergence_flux_pairing.
    rewrite /elliptic_form_value sform_subE.
    change (dot (G x) (d phi x)-(dot (g x) (d phi x)+(elliptic_form_value A0 (G x) (d phi x)-
      elliptic_form_value (a x) (G x) (d phi x))) =
      elliptic_form_value (a x) (G x) (d phi x)-dot (g x) (d phi x)).
    by rewrite hRef; ring.
  by rewrite e0 eV subrr in h.
have hLoad0 : load (F 0%N)=g.
  apply: funext=> x; rewrite /load hZero.
  have h0 : flux (A0-a x) 0=0.
    apply: (@inner_left_separates R H dot hH)=> v0.
    by rewrite giusti_10_42_divergence_flux_pairing (bil0l (elliptic_form_symmetric_bilinear _).1).
  by rewrite h0 addr0.
have [s [_ hs]] := divergence_equation (Q 0%N) hPhi.
rewrite hLoad0 in hs.
exists s; split; last exact hs.
have h := real_total_integral_add hm hId hs.
have ePair : (fun x => (elliptic_form_value (a x) (G x) (d phi x)-dot (g x) (d phi x))+
    dot (g x) (d phi x)) = fun x => elliptic_form_value (a x) (G x) (d phi x).
  by apply: funext=> x; rewrite subrK.
by rewrite ePair add0r in h.
Qed.
End UnitBallNearIdentityEquation.
