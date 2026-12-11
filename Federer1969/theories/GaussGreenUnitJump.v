(** Federer (1969), 4.5.6, pp. 478–479. A positive planar jump
    of a characteristic current has multiplicity one. The two
    constant values are recovered by the top-degree constancy theorem. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates ExteriorGrading FiniteExteriorPowers RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  CurrentSpaces CurrentDensityUP CurrentDensityAction
  CurrentBoundary CurrentSupportGeometry TopCurrentConstancy
  TopDensityOpenAlmostConstancy EuclideanFundamentalCurrent
  EuclideanLebesgueDimensions
  CurrentOpenConstantDensity CurrentOpenRestrictionIdentity
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureAlmostPositiveWitness
  CharacteristicFunctionUP CharacteristicFunctionSealed.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenUnitJump.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable j : nat.
Local Notation n := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@full_current_space R h2 n n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Local Notation chi A := (@CharacteristicFunction.value R X A).

(** Source for [gauss_green_characteristic_jump_value]: the constancy
    argument in 4.5.6, p. 479. The limiting top current is characteristic.
    The nonzero planar boundary fixes its orientation and multiplicity. *)
Lemma gauss_green_characteristic_jump_value (A N W : set XT) (c : R)
    (B : C) :
  open W -> connected W -> (0 < Leb (W `&` N))%E ->
  (0 < Leb (W `\` N))%E -> 0 < c ->
  @is_locally_integrable_current_density R h2 n n Leb
    (fun x => (chi A x - c * chi N x) *: top) ->
  @is_current_density_action R h2 n n Leb
    (fun x => (chi A x - c * chi N x) *: top) B ->
  @current_support R h2 n setT hFull j
    (@current_boundary R h2 n j setT hFull B) `<=` ~` W ->
  c = 1 /\ measure_almost_everywhere_on Leb W [set x | A x <-> N x].
Proof.
move=> hOpen hConnected hInside hOutside hc hField hAction hBoundary.
have [d hd] := @top_current_constancy R h2 j setT hFull B W hOpen
  hConnected (subsetT _) (fun x hx => conj (Logic.I : True) (hBoundary x hx)).
rewrite euclidean_fundamental_current_open_restriction
  current_open_restriction_identity in hd.
have hSupport : @current_support R h2 n setT hFull n
    (B - d *: @euclidean_fundamental_current R h2 n) `<=` ~` W.
  by move=> x hx; exact (hd x hx).2.
have hAlmost := @top_density_open_almost_constant R h2 n
  (fun x => chi A x - c * chi N x) hField B hAction W hOpen d hSupport.
have hGood := (@measure_almost_everywhere_on_implication R X Leb W _).1 hAlmost.
have hIn : Leb (W `&` N) <> 0%E by move=> e; rewrite e ltxx in hInside.
have hOut : Leb (W `\` N) <> 0%E by move=> e; rewrite e ltxx in hOutside.
have [p [[hpW hpN] hp]] := measure_almost_positive_set_witness hm hIn hGood.
have [q [[hqW hqN] hq]] := measure_almost_positive_set_witness hm hOut hGood.
have hP : chi A p - c * chi N p = d := hp hpW.
rewrite (characteristic_on_set
  (@CharacteristicFunction.laws R X N) hpN) mulr1 in hP.
have hQ : chi A q - c * chi N q = d := hq hqW.
rewrite (characteristic_off_set
  (@CharacteristicFunction.laws R X N) hqN) mulr0 subr0 in hQ.
have chBinary x : chi A x = 0 \/ chi A x = 1.
  case: (pselect (A x)) => hx.
  - right; by rewrite (characteristic_on_set (@CharacteristicFunction.laws R X
    A) hx).
  left; by rewrite (characteristic_off_set (@CharacteristicFunction.laws R X A)
    hx).
have hd0 : d = 0.
  have [h0|h1] := chBinary q; first by rewrite h0 in hQ.
  have [h0|hP1] := chBinary p;
    rewrite h1 in hQ; rewrite ?h0 ?hP1 -hQ in hP; clear -hc hP; lra.
have hc1 : c = 1.
  rewrite hd0 in hP; have [h0|hP1] := chBinary p;
    rewrite ?h0 ?hP1 in hP; clear -hc hP; lra.
split; first exact hc1.
apply: (@measure_almost_everywhere_on_implication R X Leb W _).2.
apply: (measure_almost_everywhere_mono hm _ hGood) => x hx hWx.
have hValues : chi A x - c * chi N x = d := hx hWx.
rewrite hc1 mul1r hd0 in hValues.
have hSame : chi A x = chi N x by apply/eqP; rewrite -subr_eq0 hValues.
have hA := @CharacteristicFunction.laws R X A.
have hN := @CharacteristicFunction.laws R X N.
split.
- move=> hxA; apply: contrapT => hnN.
  rewrite (characteristic_on_set hA hxA)
    (characteristic_off_set hN hnN) in hSame.
  by move: (oner_neq0 R); rewrite hSame eqxx.
- move=> hxN; apply: contrapT => hnA.
  by rewrite (characteristic_off_set hA hnA)
    (characteristic_on_set hN hxN) in hSame;
    move: (oner_neq0 R); rewrite -hSame eqxx.
Qed.
End GaussGreenUnitJump.
