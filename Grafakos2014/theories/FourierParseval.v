(** Grafakos (2014), Theorem 2.2.14(3)–(4), pp. 112–113.
    Apply the Fubini exchange to the components of the transform of
    the second input and use inversion. Taking equal inputs gives
    Plancherel's identity for the squared norms. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions RealMetricBackground BorelFunctionUP BorelFunctionBasic
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  SummableRealFunctionUP SummableRealArithmetic.
From Grafakos2014 Require Import FourierPhase FourierDerivative FourierSummability FourierExchangePair.
From Grafakos2014 Require Import GaussianFourierInversion.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FourierParseval.
Variables (R : realType) (n : nat).
Local Notation T := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation M := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).
Local Notation TF := (@grafakos_fourier_real_function R n).
Local Notation cos := (@grafakos_fourier_cos R n).
Local Notation sin := (@grafakos_fourier_sin R n).
Local Notation Re f := (fun x : T => ((TF f x).1 : M)).
Local Notation Im f := (fun x : T => ((TF f x).2 : M)).

Theorem grafakos_2_2_14_real_parseval (f g : T -> M) B :
  is_borel_function f -> summable_real_functions Leb f ->
  continuous g -> (forall x, `|g x| <= B) -> summable_real_functions Leb g ->
  is_borel_function (Re g) -> is_borel_function (Im g) ->
  summable_real_functions Leb (Re g) -> summable_real_functions Leb (Im g) ->
  exists c : R, Int (fun x : T => f x*g x) c /\
    Int (fun x : T => (TF f x).1*(TF g x).1+(TF f x).2*(TF g x).2) c.
Proof.
move=> hf hfI hg hgBound hgI hRe hIm hReI hImI.
have [a ha] := @summable_real_absolute R T Leb hLeb f hfI.
have [b hb] := @summable_real_absolute R T Leb hLeb (Re g) hReI.
have [d hd] := @summable_real_absolute R T Leb hLeb (Im g) hImI.
have hInv x : (TF (Re g) x).1+(TF (Im g) x).2 = g x.
  have [hG _] := @grafakos_2_2_14_real_inversion R n g B x hg hgBound hgI hRe hIm hReI hImI.
  have [hR _] := @grafakos_fourier_lone_integrable R n (Re g) b hReI hb x.
  have [_ [hI _]] := @grafakos_fourier_lone_integrable R n (Im g) d hImI hd x.
  have hD := @real_total_integral_subtract R T Leb hLeb _ _ _ _ hR hI.
  rewrite opprK in hD.
  have hP : Int (fun y : T => (TF g y).1*cos x y-(TF g y).2*sin x y)
      ((TF (Re g) x).1+(TF (Im g) x).2).
    apply: (measure_integral_graph_equivalent _ hD)=> y z.
    by rewrite !real_total_integrand_graph !(mulrC (_ x y)).
  exact: EFin_inj (measure_integral_unique hP hG).
have [c [j [hc [hc' _]]]] :=
  @grafakos_2_2_14_real_exchange R n f (Re g) a b hf hRe hfI hReI ha hb.
have [k [l [_ [_ [hl hl']]]]] :=
  @grafakos_2_2_14_real_exchange R n f (Im g) a d hf hIm hfI hImI ha hd.
exists (c+l); split.
- have h := @real_total_integral_add R T Leb hLeb _ _ _ _ hc hl.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  by rewrite !real_total_integrand_graph -mulrDr hInv.
have h := @real_total_integral_add R T Leb hLeb _ _ _ _ hc' hl'.
apply: (measure_integral_graph_equivalent _ h)=> x z.
by rewrite !real_total_integrand_graph (mulrC (Re g x)) (mulrC (Im g x)).
Qed.

Theorem grafakos_2_2_14_real_plancherel (f : T -> M) B :
  continuous f -> (forall x, `|f x| <= B) -> summable_real_functions Leb f ->
  is_borel_function (Re f) -> is_borel_function (Im f) ->
  summable_real_functions Leb (Re f) -> summable_real_functions Leb (Im f) ->
  exists c : R, Int (fun x : T => (f x)^+2) c /\
    Int (fun x : T => (TF f x).1^+2+(TF f x).2^+2) c.
Proof.
move=> hf hB hF hRe hIm hReI hImI.
have h := @grafakos_2_2_14_real_parseval f f B (continuous_borel_function hf)
  hF hf hB hF hRe hIm hReI hImI.
have hp : (fun x : T => (f x)^+2) = (fun x => f x*f x).
  by apply: funext=> x; rewrite expr2.
have hq : (fun x : T => (TF f x).1^+2+(TF f x).2^+2) =
    (fun x => (TF f x).1*(TF f x).1+(TF f x).2*(TF f x).2).
  by apply: funext=> x; rewrite !expr2.
by rewrite hp hq.
Qed.
End FourierParseval.
