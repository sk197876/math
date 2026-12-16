(** Menne (2013), Lemma 3.6, p. 725, with zero right-hand
    side. Subtract the translated and original tested equations
    on the smaller ball and identify the actual gradient quotient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom InnerMetric InnerNorm InnerNormedTopology HilbertFormCompactness RealNormUP
  InnerProductUP SymmetricForms EllipticSystemForms Bilinear CoveringFamilyUP
  NormDifferentialUP NormOpenDomainLaws CurrentMapDifferential
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralUniqueness MeasureIntegralAlmostEquality MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction SummableRealFunctionUP SummableRealArithmetic
  PartialFunctionBasic LatticeL1ApproximationLaws.
From Giusti2003 Require Import InteriorVolumeTranslation BoundaryDivergenceEquationRestriction.
From GT2001 Require Import PotentialMorreyMollification.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ShiftedWeakGradientEquation.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation bil := (@elliptic_form_value R H).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation B a r := [set x : T | NX (x-a) < r].
Local Notation hB a r := (@gt_ball_norm_domain_interior R m a r).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation d W phi := (@current_map_differential R m k W phi).
Local Notation I W F a := (is_measure_integral (mu W) (real_total_integrand F) a%:E).

Variable A0 : A.
Hypothesis hA0 : forall v w, bil A0 v w=dot v w.
Variables (a : T) (r h : R) (z : X).
Hypotheses (hh : 0 < h) (hz : NX z <= h).
Local Notation U := (B a r).
Local Notation W := (B a (r-h)).
Local Notation P := (B (a-z) r).
Local Notation tau := (fun x : T => (z+x : T)).
Local Notation zeroH := (fun _ : T => (0 : H)).
Local Notation zeroY := (fun _ : T => (0 : Y)).

Local Lemma restrict_homogeneous_flux (V : set T) (F : X -> H) :
  (forall x, V x -> norm_domain_interior NX V x) -> W `<=` V ->
  (forall phi, is_elliptic_system_test V phi -> I V (fun x => bil A0 (F x) (d V phi x)) 0) ->
  forall phi, is_elliptic_system_test W phi -> I W (fun x => bil A0 (F x) (d W phi x)) 0.
Proof.
move=> hV hIn hEq phi hPhi.
have hWeak th : is_elliptic_system_test V th -> exists v : R,
    I V (fun x => bil A0 (F x) (d V th x)) v /\
    I V (fun x => bil A0 (zeroH x) (d V th x)) v.
  move=> hTh; exists 0; split; first exact: hEq.
  apply: (measure_integral_graph_equivalent _ (real_total_zero_integral (hm V)))=> x y.
  by rewrite !real_total_integrand_graph (bil0l (elliptic_form_symmetric_bilinear A0).1).
have [v [hv hv0]] := @giusti_10_57_weak_divergence_equation_restrict R m k V W hV hIn
  (@gt_ball_lebesgue_measurable R m a (r-h)) (fun _ => A0) (fun _ => A0) F zeroH hWeak phi hPhi.
have h0 : I W (fun x => bil A0 (zeroH x) (d W phi x)) 0.
  apply: (measure_integral_graph_equivalent _ (real_total_zero_integral (hm W)))=> x y.
  by rewrite !real_total_integrand_graph (bil0l (elliptic_form_symmetric_bilinear A0).1).
by rewrite -(EFin_inj (measure_integral_unique hv0 h0)).
Qed.

Theorem menne_3_6_shifted_homogeneous_gradient_equation (F : X -> H) (Flux : H -> H) (C : X -> A) :
  (forall phi, is_elliptic_system_test U phi -> I U (fun x => dot (Flux (F x)) (d U phi x)) 0) ->
  (forall x v, W x -> dot (Flux (F (tau x))) v-dot (Flux (F x)) v =
    h*bil (C x) (h^-1*:(F (tau x)-F x)) v) ->
  forall phi, is_elliptic_system_test W phi ->
    I W (fun x => bil (C x) (h^-1*:(F (tau x)-F x)) (d W phi x)) 0.
Proof.
move=> hStat hLin phi hPhi.
have hSubU : W `<=` U.
  by move=> x hx; apply: lt_le_trans hx _; rewrite lerBlDr lerDl ltW.
have eCenter (x : T) : z+x-a = x-(a-z) by rewrite opprB addrA [z+x]addrC addrAC.
have eP : [set x : T | U (tau x)] = P.
  apply/seteqP; split=> x.
  - by change (NX (z+x-a) < r -> NX (x-(a-z)) < r); rewrite eCenter.
  by change (NX (x-(a-z)) < r -> NX (z+x-a) < r); rewrite eCenter.
have hSubP : W `<=` P.
  move=> x hx; change (NX (x-(a-z)) < r).
  have e : x-(a-z)=(x-a)+z by rewrite opprB addrA addrAC.
  rewrite e; apply: le_lt_trans (real_seminorm_triangle GX.1 (x-a) z) _.
  have hLT : NX (x-a)+NX z < (r-h)+h := ltr_leD hx hz.
  by rewrite subrK in hLT.
have hU0 th : is_elliptic_system_test U th -> I U (fun x => bil A0 (Flux (F x)) (d U th x)) 0.
  move=> ht; apply: (measure_integral_graph_equivalent _ (hStat th ht))=> x y.
  by rewrite !real_total_integrand_graph hA0.
have hU1 th : is_elliptic_system_test U th -> exists v : R,
    I U (fun x => bil A0 (Flux (F x)) (d U th x)) v /\ I U (fun x => dotY (zeroY x) (th x)) v.
  move=> ht; exists 0; split; first exact: hU0.
  apply: (measure_integral_graph_equivalent _ (real_total_zero_integral (hm U)))=> x y.
  by rewrite !real_total_integrand_graph (bil0l (inner_bilinear (@euclidean_inner_productP R k))).
have hShift := @giusti_10_34_translated_volume_equation R m k z U (hB a r) A0
  (fun x => Flux (F x)) zeroY hU1.
rewrite eP in hShift.
have hP0 th : is_elliptic_system_test P th -> I P (fun x => bil A0 (Flux (F (tau x))) (d P th x)) 0.
  move=> ht; have [v [hv hV]] := hShift th ht.
  have h0 : I P (fun x => dotY (zeroY (tau x)) (th x)) 0.
    apply: (measure_integral_graph_equivalent _ (real_total_zero_integral (hm P)))=> x y.
    by rewrite !real_total_integrand_graph (bil0l (inner_bilinear (@euclidean_inner_productP R k))).
  by rewrite -(EFin_inj (measure_integral_unique hV h0)).
have h1 := @restrict_homogeneous_flux P (fun x => Flux (F (tau x))) (hB (a-z) r) hSubP hP0 phi hPhi.
have h0 := @restrict_homogeneous_flux U (fun x => Flux (F x)) (hB a r) hSubU hU0 phi hPhi.
have hs := @real_total_integral_subtract R T (mu W) (hm W) _ _ _ _ h1 h0.
rewrite subrr in hs.
have hs' := @real_total_integral_scale R T (mu W) (hm W) _ 0 h^-1 hs.
rewrite mulr0 in hs'.
apply: (@measure_integral_almost_equal R T (mu W) (hm W) _ _ _ hs').
apply: (@measure_almost_everywhere_mono R T (mu W) (hm W) _ _ _
  (@measure_restrict_almost_everywhere_set R T Leb hLeb W))=> x hx.
exists (bil (C x) (h^-1*:(F (tau x)-F x)) (d W phi x))%:E.
by rewrite !real_total_integrand_graph !hA0 hLin // mulrA mulVf ?gt_eqF // mul1r.
Qed.
End ShiftedWeakGradientEquation.
