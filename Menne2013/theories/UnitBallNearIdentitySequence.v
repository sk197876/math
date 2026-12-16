(** Menne (2013), Theorem 3.2, p. 722. Iterate the Laplace
    operator with the coefficient correction. Separate the uniform
    finite-exponent bound and the quadratic bound for successive
    gradient differences. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom InnerMetric InnerNorm HilbertFormCompactness RealMetricBackground BorelFunctionUP
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureIntegralUniqueness LatticeL1ApproximationLaws MeasurableFunctionUP MeasurableTotalBasic PartialFunctionBasic SummableRealFunctionUP
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpNormLaws TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP.
From Giusti2003 Require Import DirichletDivergenceData BoundaryDivergenceCoefficientFlux.
From Menne2013 Require Import UnitBallNearIdentityStep.
From Menne2013 Require Import UnitBallNearIdentityContraction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section UnitBallNearIdentitySequence.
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

Variable p : R.
Hypothesis hp : 2 <= p.
Local Notation len f := (fun x : T => NH (f x)).
Local Notation L f := (total_scalar_lp mu p%:E (len f)).
Local Notation N f := (finite_total_scalar_lp_norm mu p%:E (len f)).
Local Notation good F := (M F /\ (exists b, Int (Sq F) b) /\ L F).

Theorem menne_3_2_dirichlet_iteration_sequence :
  exists eps K : R, 0 < eps <= 1/2 /\ 0 < K /\
  forall (A0 : A) (a : X -> A) (g : X -> H) delta,
    0 <= delta <= eps -> (forall x, B x -> (op (A0-a x)%R <= delta%:E)%E) ->
    (forall v w, is_borel_function (fun x : T => (elliptic_form_value (a x) v w : RT))) ->
    M g -> L g ->
    let load (W : X -> H) x := g x + flux (A0-a x) (W x) in
    exists (F : nat -> X -> H) (Q : forall j : nat, P (load (F j))) (b : nat -> R),
      F 0%N=(fun _=>0) /\
      (forall j, F j.+1=dQ (Q j)) /\
      (forall j, good (F j) /\ N (F j) <= 2*K*N g) /\
      forall j, Int (Sq (fun x => F j.+1 x-F j x)) (b j) /\ b j.+1 <= 2*delta^+2*b j.
Proof.
have [K [hK hOne]] := @menne_3_2_unit_ball_dirichlet_iteration R n k p hp.
pose eps := Num.min (1/2) (1/(2*K)).
have hDen : 0 < 2*K by rewrite mulr_gt0 ?ltr0n.
have hHalf : 0 < (1/2:R) by rewrite divr_gt0 ?ltr0n.
exists eps,K; split.
- by rewrite /eps lt_min !divr_gt0 ?ltr0n ?hDen // ge_min lexx.
split; first exact hK.
move=> A0 a g delta /andP [hd hde] hA hB hG hg load.
have hDelK : K*delta <= 1/2.
  have hD : delta <= 1/(2*K) by apply: le_trans hde _; rewrite /eps ge_min lexx orbT.
  have h := @ler_wpM2l R K (ltW hK) _ _ hD.
  have e : K*(1/(2*K)) = 1/2.
    by field; rewrite ?pnatr_eq0 ?gt_eqF.
  by rewrite e in h.
have hg0 : 0 <= N g := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws hm p%:E) hg.
pose V := {F : X -> H | good F}.
pose F0 (_ : X) := (0 : H).
have e0 : Sq F0 = (fun _=>0) by apply: funext=> x; rewrite /F0 inner_norm0 expr0n.
have hF0 : good F0.
  split; first exact: (@measurable_total_constant R T HT mu hm 0).
  split; first by exists 0; rewrite e0; exact: (@real_total_zero_integral R T mu hm).
  have e : len F0 = (fun _=>0) by apply: funext=> x; rewrite /F0 inner_norm0.
  rewrite e; apply: (@total_scalar_lp_zero R T mu hm); rewrite lee_fin.
  exact: le_trans (ler1n R 2) hp.
pose v0 : V := exist _ F0 hF0.
have hEx (v : V) : exists w : V, exists Q : P (load (proj1_sig v)),
    proj1_sig w = dQ Q /\ N (proj1_sig w) <= K*(N g+delta*N (proj1_sig v)).
  have [hF [[d hd'] hLp]] := proj2_sig v.
  have [Q [hLpQ hQ]] := hOne A0 a (proj1_sig v) g d delta hd hA hB hF hd' hG hLp hg.
  have [hM' hQ2] := divergence_gradient_quadratic Q.
  have hP : good (dQ Q) by split=> //; split; [eexists; exact hQ2|exact hLpQ].
  by exists (exist _ (dQ Q) hP),Q.
have [step hStep] := choice hEx.
pose v j := iter j step v0.
pose F j : X -> H := proj1_sig (v j).
pose Q j := proj1_sig (cid (hStep (v j))).
have hQ j := proj2_sig (cid (hStep (v j))).
have hk0 : 0 <= K := ltW hK.
have hCap j : N (F j) <= 2*K*N g.
  elim: j=> [|j hj].
  - have e : len (F 0%N)=(fun _=>0) by apply: funext=> x; rewrite /F /v /= /F0 inner_norm0.
    have hpE : (1 <= p%:E)%E by rewrite lee_fin; exact: le_trans (ler1n R 2) hp.
    rewrite e /finite_total_scalar_lp_norm (@total_scalar_lp_norm_zero R T mu hm p%:E hpE).
    by rewrite /= !mulr_ge0 ?ler0n.
  apply: le_trans (hQ j).2 _.
  have hProd := @ler_wpM2l R delta hd _ _ hj.
  have h := @ler_wpM2l R K hk0 _ _ (lerD (lexx (N g)) hProd).
  refine (le_trans h _).
  have hG1 := @ler_wpM2r R _ (mulr_ge0 hk0 hg0) _ _ hDelK.
  have e1 : K*(N g+delta*(2*K*N g)) = K*N g+2*(K*delta)*(K*N g) by ring.
  have e2 : K*N g+2*(1/2)*(K*N g) = 2*K*N g.
    by field; rewrite ?pnatr_eq0.
  rewrite e1 -e2; apply: lerD (lexx _) _.
  have e t : 2*t*(K*N g) = 2*(t*(K*N g)) by ring.
  rewrite !e.
  exact: (@ler_wpM2l R 2 (ler0n R 2) _ _ hG1).
pose diff j x := F j.+1 x-F j x.
have hF j : good (F j) := proj2_sig (v j).
have hDiff j : M (diff j) /\ exists c, Int (Sq (diff j)) c.
  elim: j=> [|j [hM [c hc]]].
  - have e : diff 0%N=F 1%N by apply: funext=> x; rewrite /diff /F /v /= /F0 subr0.
    rewrite e; exact: (conj (hF 1%N).1 (hF 1%N).2.1).
  have h := @menne_3_2_dirichlet_iterate_difference R n k A0 a (F j.+1) (F j) g c delta
    hd hA hB hM hc (Q j.+1) (Q j).
  rewrite -(hQ j.+1).1 -(hQ j).1 in h.
  have [hM1 [d [hd' _]]] := h.
  by split=> //; exists d.
have [b hB0] := choice (fun j => (hDiff j).2).
exists F,Q,b; split; first by [].
split; first exact: (fun j => (hQ j).1).
split; first by move=> j; split; [exact: hF|exact: hCap].
move=> j; split; first exact: hB0.
have h := @menne_3_2_dirichlet_iterate_difference R n k A0 a (F j.+1) (F j) g (b j) delta
  hd hA hB (hDiff j).1 (hB0 j) (Q j.+1) (Q j).
rewrite -(hQ j.+1).1 -(hQ j).1 in h.
have [_ [d [hd' hSmall]]] := h.
have eD : d=b j.+1 := EFin_inj (measure_integral_unique hd' (hB0 j.+1)).
by rewrite -eD.
Qed.
End UnitBallNearIdentitySequence.
