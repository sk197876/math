(** MK2, Lemma 6.11, p. 18. Choose the coefficient's
    weak coordinate partials before choosing the Sobolev unknown.
    Gilbarg–Trudinger (7.18) then gives the product identity for
    every member of the Sobolev domain. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormMetric
  EllipticSymbolOperator EuclideanCoordinateHom FiniteCoordinates NormDifferentialUP SymmetricForms MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP TotalScalarLpUP.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevLipschitzProduct.
From MK2 Require Import EllipticCoordinates.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletCoefficientData.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hX)).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation e := (@coordinate_basis R m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set XT.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set T)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hm := (measure_restrict_is_measure hLeb (U : set T)).
Local Notation L p := (total_scalar_lp mu p%:E).
Local Notation Weak i := (has_weak_derivative hU (gt_one_coordinate_multiindex i)).
Local Notation I := ('I_m * 'I_k * 'I_m * 'I_k)%type.
Local Notation Derivative := ('I_m -> 'I_k -> 'I_m -> 'I_k -> X -> Hom X R^o).
Variable a : X -> A.
Local Notation c i j l b := (fun x => @elliptic_coefficient R m k (a x) i j l b).

Theorem mk2_6_11_fixed_coefficient_products B Lambda :
  0 <= B -> 0 <= Lambda ->
  (forall i j l b x, U x -> `|c i j l b x| <= B) ->
  (forall i j l b x y, U x -> U y -> `|c i j l b x-c i j l b y| <= Lambda*NX (x-y)) ->
  exists DA : Derivative,
    (forall i j l b x, `|DA i j l b x (e i)| <= Lambda) /\
    (forall i j l b, measure_almost_everywhere mu [set x : T | U x /\
      has_norm_differential NX NS U (c i j l b) x (DA i j l b x)]) /\
    forall i j l b p mass (u w : X -> R), 1 < p -> 0 <= mass -> mu setT=mass%:E ->
      L p u -> L p w -> Weak i u w ->
      L p (fun x => c i j l b x*u x) /\
      L p (fun x => c i j l b x*w x+DA i j l b x (e i)*u x) /\
      Weak i (fun x => c i j l b x*u x) (fun x => c i j l b x*w x+DA i j l b x (e i)*u x).
Proof.
move=> hB hL hAb hAl.
have hData (ijlb : I) : exists alpha : X -> Hom X R^o,
    let: (i,j,l,b) := ijlb in
    (forall x, `|alpha x (e i)| <= Lambda) /\
    measure_almost_everywhere mu [set x : T | U x /\
      has_norm_differential NX NS U (c i j l b) x (alpha x)] /\
    forall p mass (u w : X -> R), 1 < p -> 0 <= mass -> mu setT=mass%:E ->
      L p u -> L p w -> Weak i u w ->
      L p (fun x => c i j l b x*u x) /\
      L p (fun x => c i j l b x*w x+alpha x (e i)*u x) /\
      Weak i (fun x => c i j l b x*u x) (fun x => c i j l b x*w x+alpha x (e i)*u x).
  case: ijlb=> [[[i j] l] b].
  have [d [_ [hd [hAE hProduct]]]] := @gt_7_18_weak_lipschitz_coefficient_product R m U hU hUM i
    (c i j l b) B Lambda hB hL (hAb i j l b) (hAl i j l b).
  have hD x : exists D : Hom X R^o, D (e i)=d x /\
      ((exists E, has_norm_differential NX NS U (c i j l b) x E /\ d x=E (e i)) ->
        has_norm_differential NX NS U (c i j l b) x D).
    case: (pselect (exists E, has_norm_differential NX NS U (c i j l b) x E /\ d x=E (e i)))=> [[D [hD he]]|hNone].
    - by exists D; split=> //.
    exists (@coordinate_hom R m R^o (fun _ => d x)); split; last by move=> h; contradiction.
    rewrite coordinate_homE (bigD1 i) //= /coordinate_basis ffunE eqxx scale1r.
    rewrite big1 ?addr0 // => z hz.
    by rewrite ffunE (negbTE hz) scale0r.
  have [D hD0] := choice hD.
  exists D; split; first by move=> x; rewrite (hD0 x).1.
  split.
  - apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hAE)=> x [hx hGrad].
    by split=> //; exact: (hD0 x).2 hGrad.
  move=> p mass u w hp hm0 hmE hu hw hWeak.
  have e0 : (fun x => c i j l b x*w x+D x (e i)*u x) = (fun x => c i j l b x*w x+d x*u x).
    by apply: funext=> x; rewrite (hD0 x).1.
  rewrite e0.
  exact: (@hProduct p mass u w hp hm0 hmE hu hw hWeak).
have [D hD] := choice hData.
exists (fun i j l b => D (i,j,l,b)); split; first by move=> i j l b x; exact: (hD (i,j,l,b)).1 x.
split; first by move=> i j l b; exact: (hD (i,j,l,b)).2.1.
by move=> i j l b; exact: (hD (i,j,l,b)).2.2.
Qed.
End DirichletCoefficientData.
