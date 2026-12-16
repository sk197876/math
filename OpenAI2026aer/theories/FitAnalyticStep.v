(** OpenAI (2026), Lemma 7.1. Improvement of the first moment on a smaller patch *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitAssociative FitLeibniz FitCommuting FitSecondOrder FitAbsorb FitLocality FitEqual FitBalance FitMomentTensor
  FitJacobi FitJacobiExpansion FitMomentOperator FitResolvent FitEllipticMap FitSystemInterior
  FitRows FitBootstrap FitHomogeneous FitApproximation.
From OpenAI2026aer Require Import FitProjected FitDensityRule FitProjectedMass FitProjectedFlux
  FitFields FitProjectedData.
From OpenAI2026aer Require Import FitProjectedPair FitPairFlux.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm.
From OpenAI2026aer Require Import FitCharacter FitEvaluation FitRecovery FitPairSolution FitPairAnchor.
From OpenAI2026aer Require Import FitMatrix FitMetric FitGraphJets FitGraphOperator FitDrift
  FitGraphSecant FitGraphFlux FitMinimalEquation FitConjugate FitStar FitRealIteration
  FitPairPrepare FitUpdateStep FitLinearResidual.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitAnalyticStep.
Variables (R : realType) (m : nat).
Local Notation L := {ffun 'I_m -> int}.
Local Notation nu k i := (((k : L) i)%:~R : R).
Local Notation F := (@aer_fit_frequency R m).
Local Notation w := (@aer_fit_weight R m).
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation CR := (restricted_space emb C^o).
Local Notation ii := (ComplexScalars.ii R).
Local Notation N := (@complex_modulus R).
Local Notation gn := (@complex_modulus_real_norm R).
Local Notation wp := (@aer_fit_weight_positive R m).
Local Notation coeff := (L -> C).

Local Notation W := (@aer_fit_wiener R m).
Local Notation complete := (@complex_scalar_norm_complete R).
Local Notation sum := (@aer_fit_sum R _ CR N).
Local Notation mul := (@aer_fit_multiply R m).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation idx := (option 'I_m).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation add a b := (fun k => a k+b k).
Local Notation sub a b := (fun k => a k-b k).
Local Notation sq z := (mul z z).
Variable l : nat.
Local Notation J := [the finType of 'I_l].
Local Notation field := (J -> coeff).
Local Notation flow := (J -> 'I_m -> coeff).
Local Notation drift := (J -> J -> 'I_m -> coeff).
Local Notation F0 := (@aer_fit_admits R m).
Local Notation E := (@aer_fit_equal R m).
Local Notation S := (@aer_fit_system R m J).
Local Notation M := (m%:R : R).
Local Notation Y := (#|J|%:R : R).

Local Notation tensor := (J -> 'I_m -> 'I_m -> coeff).
Local Notation plust a b := (fun r i j => add (a r i j) (b r i j)).
Local Notation plusf a b := (fun r i => add (a r i) (b r i)).

Local Notation pair := (('I_m * 'I_m)%type).
Local Notation labels :=
  ([the finType of ((pair * (bool*bool)) + ((J * pair) * bool))%type]).
Local Notation base := ('I_m -> 'I_m -> coeff).
Local Notation cst := (@aer_fit_constant R m).
Variables (G : base) (f : field).
Local Notation Z := (@aer_fit_graph_flux R m l f G).
Local Notation slope := (@aer_fit_slope R m l f).
Local Notation D := (fun i j => sub (G i j) (cst (i == j)%:R)).
Local Notation source := (@aer_fit_jacobi_source m J).
Local Notation first := (@aer_fit_jacobi_first m J).
Local Notation second := (@aer_fit_jacobi_second m J).
Local Notation c := (@aer_fit_jacobi_coefficient R m J G D Z).
Local Notation P := (@aer_fit_balance R m J Z).
Local Notation op0 := (@aer_fit_jacobi R m J G D Z).
Local Notation div0 := (@aer_fit_tensor_flux R m J).
Variables (T : int) (eps : R) (n : nat) (B0 C0 A : R).
Local Notation Q := ((m+2)%:Z).
Local Notation s := (-Q).
Local Notation t := (s-2).
Local Notation auxiliary := (`|s|+n%:Z+4).
Local Notation J1 := [the finType of 'I_1].
Local Notation single :=
  ([the finType of ((pair * (bool*bool)) + ((J1 * pair) * bool))%type]).
Local Notation H0 := ((1+m%:R)^+2*(1+B0)+1).
Local Notation budget I := (@aer_fit_interior_budget R m I B0 (2*eps) (C0*C0)).
Local Notation gain I := ((@aer_fit_interior_cost R (budget I) n).1).
Local Notation cost I u := (M*(M*u)+#|I|%:R*(M*(eps*(M*u)))).
Local Notation massPrice u := (2*(H0*cost J1 u)).
Local Notation heightPrice u := (2*(H0*(u+cost J u))).
Local Notation op1 := (@aer_fit_density_laplacian R m G).
Local Notation restrict := (@aer_fit_cut_system R m J).
Local Notation sizes := (@aer_fit_pair_cost R m l eps n B0 C0 A).
Variables (b z : coeff) (data : @aer_fit_fields R m l) (a : R).
Local Notation u := (aer_fit_field_mass data).
Local Notation U := (aer_fit_field_height data).
Local Notation hor := (aer_fit_field_horizontal data).
Local Notation normal := (aer_fit_field_normal data).
Local Notation firstMom := (aer_fit_field_tensor data).
Local Notation defect := (@aer_fit_flux_defect R m J Z slope hor normal).
Hypotheses (bottom : `|s|+2 <= T) (ep : 0 <= eps) (bp : 0 <= B0)
  (gb : forall i j, W (T+2) (G i j) 2)
  (db : forall i j, W (T+2) (D i j) eps)
  (zb : forall r h i, W T (Z r h i) eps)
  (order : s+n%:Z = T+2)
  (unit : b 0 = 1) (bb : W T b B0) (zc : W auxiliary z C0)
  (small1 : H0*(#|single|%:R*(2*eps)) <= 1/2)
  (small : H0*(#|labels|%:R*(2*eps)) <= 1/2)
  (off : mul (sq z) b = zero)
  (ap : 0 <= A) (amp : 0 <= a <= 1)
  (main : @aer_fit_projected_data R m l data Z slope G z a A).


Variables (w0 : coeff) (B delta : R).
Local Notation L0 := (B*sizes.1.2).
Local Notation bound := (B*B*(M*(A+L0))*(a+delta)).
Local Notation err := (B*B*(M*(A+2*L0))*a).
Local Notation flux := (@aer_fit_moment_flux R m G).
Hypotheses (wc : W auxiliary w0 B) (wz : mul w0 (sq z) = w0)
  (dp : 0 <= delta) (close : forall i j, W `|s| (D i j) delta).
Variables (eta v x : coeff) (inner radius limit : R).
Local Notation cube := (@aer_fit_cube R m).
Local Notation V := (@aer_fit_function R m).
Local Notation NO := (inner_norm (@euclidean_inner_productP R m)).
Local Notation top := (T+1).
Local Notation anchor := (@aer_fit_pair_anchor R m s top sizes.1.1 B inner L0 (B*B*(M*(A+L0))) limit).
Local Notation reciprocal := (2*(2*B/inner)).
Hypotheses (anchor0 : anchor) (smallA : 0 <= a <= limit)
  (smallD : 0 <= delta <= limit)
  (ec : W (`|s-1|+1) eta B) (ew : mul eta w0 = eta) (ez : mul eta z = eta)
  (e2 : W (T+2) (sq eta) B) (vc : W (T+2) v B) (xc : W (T+2) x B)
  (xw : mul x w0 = x) (xz : mul x z = x) (xz2 : mul x (sq z) = x)
  (xa : W auxiliary x B) (one : radius <= 1)
  (support : forall y, cube y -> V v y != 0 -> NO y <= radius)
  (plateau : forall y, NO y <= radius -> V (sq eta) y = 1)
  (xv : mul x v = x) (lower : inner <= N (mul x u 0)).
Variables (alpha y : R) (v0 x0 : coeff).
Local Notation P1 := (@aer_fit_nonlinear R m l).
Local Notation K := (@aer_fit_secant_size R m l).
Local Notation labels0 := ([the finType of (('I_m * 'I_m)+('I_m * 'I_l))%type]).
Local Notation star := (@aer_fit_conjugate R m).
Local Notation real := (@aer_fit_real_system R m 'I_l).
Local Notation add0 f g := (fun j k => f j k+g j k).
Local Notation fourth b := (sq (sq b)).
Local Notation high := (`|s|+n.+1%:Z+4).
Local Notation metric := (@aer_fit_metric R m l top).
Local Notation loss := (B*B*(M*(A+2*L0))).
Local Notation update := (@aer_fit_update_cost R m l alpha n.+1 B0 B sizes.2.1
  reciprocal eps loss sizes.1.1 sizes.1.2 sizes.2.2 A B).
Hypotheses (pos : 0 <= top) (kp : 0 <= K alpha)
  (small0 : H0*(#|labels0|%:R*K alpha) <= 1/2)
  (prior : S (top+2) f y) (fc : S (top+2) f alpha) (rf : real f)
  (gf : metric slope G alpha) (bp1 : W top b B0)
  (up : 0 <= alpha) (rb : star b = b)
  (slope0 : M*(l%:R*(alpha*alpha)) <= 1/2)
  (room : y+update.1*a <= alpha)
  (wc1 : W top w0 B) (v0c : W high v0 B)
  (v0b : mul v0 b = zero) (v0x : mul v0 (sq x) = v0)
  (x0c : W high x0 B) (x0t : W top x0 B) (x0a : W auxiliary x0 B)
  (x0v0 : mul x0 v0 = x0) (x0v : mul x0 v = x0)
  (x0z : mul x0 (sq z) = x0) (rx : star x0 = x0)
  (offx : mul (fourth x0) b = zero)
  (old : forall r, mul (fourth x0) (P1 f G r) = zero)
  (ru : star u = u) (rh : real U).


(** Source for [aer_fit_analytic_step]: blueprint eq:ce:moment.
    Start from the projected mass and height of a stationary
    chart. The estimates for the mass and its inverse are
    retained for the comparison of overlapping graphs. *)
Theorem aer_fit_analytic_step :
  exists c D0 mass e, [ /\ S (top+2) c (update.1*a), real c,
    metric (@aer_fit_slope R m l (add0 f c)) D0 alpha,
    S (top+2) (add0 f c) alpha &
    [ /\ (forall r, mul (fourth x0) (P1 (add0 f c) D0 r) = zero),
        (forall r, W s (mul x0 (sub (U r) (mul (c r) u))) (update.2*a^+2)),
        W top mass sizes.1.1, W top e reciprocal &
        W s (mul x0 (sub u mass)) (B*sizes.1.2*a) /\
        mul x0 (mul mass e) = x0 ] ].
Proof.
have [mass [h [e [mc hc rc inv [flux0 local]]]]] :=
  @aer_fit_pair_prepare R m l G Z T eps n B0 C0 A b z data slope a
    bottom ep bp gb db zb order unit bb zc small1 small off ap amp main
    w0 B delta wc wz dp close eta v x inner radius limit anchor0 smallA smallD
    ec ew ez e2 vc xc xw xz xz2 xa one support plateau xv lower.
have [_ _ density moment] := local w0 B wc wz.
have [near height _ _] := local x0 B x0a x0z.
have le : top <= T+2 by rewrite lerD2l.
have xt := aer_fit_wiener_order le (le_refl _) xc.
have dt i j := aer_fit_wiener_order le (le_refl _) (db i j).
have zle : top-2 <= T by rewrite lerBlDr lerD2l.
have zt r i j := aer_fit_wiener_order zle (le_refl _) (zb r i j).
have invx := inv x B xt xv.
have inv0 := inv x0 B x0t x0v.
have bot : `|s|+3 <= top.
  rewrite (_ : `|s|+3 = `|s|+2+1); last by ring.
  by rewrite lerD2r.
have ord : s+n.+1%:Z = top+2.
  rewrite -(addn1 n) (PoszD n 1) addrA order; ring.
have [c [D0 [cc realc metric0 bound0 [eqn residual]]]] :=
  @aer_fit_update_step R m l top pos f G alpha s n.+1 B0 B sizes.2.1 reciprocal eps loss
    sizes.1.1 sizes.1.2 sizes.2.2 A B b v0 x w0 mass e h a B B
    fc gf ep dt zt mc hc xt rc wc1 invx xw density moment flux0
    unit small0 bot ord kp bp1 v0c v0b v0x amp y x0 u U up rb slope0 room rf
    x0c x0t x0v0 rx offx old prior (aer_fit_mass_bound main) (aer_fit_height_bound main)
    ru rh inv0 near height.
exists c, D0, mass, e; split=> //.
Qed.
End FitAnalyticStep.
