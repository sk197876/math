(** OpenAI (2026), Lemma 2.7. Account for the exceptional
    fibres of the scalar count when selecting a configuration. *)
From mathcomp Require Import all_boot all_order all_algebra all_fingroup
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic RegularMeasureContinuity
  ExtendedRealLimitBounds RegularMeasureUP MeasureSplit MeasureAlmostUP MeasureAlmostBasic.
From OpenAI2026aer Require Import SuperlevelLimit.
From OpenAI2026aer Require Import ScalarOrder OrderInterval.
From Federer Require Import MeasureFiniteUnionBound.
From OpenAI2026aer Require Import RankConcentration.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities Hom.
From OpenAI2026aer Require Import NormalList ListMatching ListDirections OrderedFibres.
From OpenAI2026aer Require Import FibreMatching FibreSelection MajorityThreshold.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MajoritySelection.
Variables (R : realType) (j q : nat).
Local Notation listQ := ('I_q -> R_n R j)%type.

(** Source for [aer_majority_selection]: blueprint lt:config,
    majority assertion. The configuration is the list of
    heights of one of the fibres of the inner ball. *)
Theorem aer_majority_selection (A G T H w delta : R) :
  0 <= A -> 0 <= G -> 0 <= T -> 0 <= H -> 0 < w -> 0 < delta ->
  exists L J K t : R, [ /\ 0 < L, 0 < J, 0 < K, 0 < t &
    forall (X : choiceType) (mu : set X -> \bar R) (U V : set X)
      (a : X -> listQ) (d s v : R), is_measure mu -> is_regular_measure mu ->
      mu U = v%:E -> w <= v -> 0 <= d -> d <= t ->
      (mu (U `&` ~` V) <= (A*d)%:E)%E ->
      aer_linear_tests mu V a L (G*(d+T*L*H/J)) (J*s*Num.sqrt d) ->
      exists x, (U `&` V) x /\
        (mu (U `&` [set y | ~ (V y /\ aer_matches (a y) (a x)
          (K*s*Num.sqrt d)%R)]) <= (delta*v)%:E)%E ].
Proof.
move=> an gn tn hn wp dp.
have [L [D [C [lp kp c1 select]]]] := aer_fibre_selection R j q.
have cn := le_trans ler01 c1.
have [J [t [jp [tp bound]]]] := aer_majority_threshold an cn gn tn (ltW lp) hn wp dp.
exists L,J,(D*J),t; split=> //; first exact (mulr_gt0 kp jp).
move=> X mu U V a d s v mm rm eq wv dn small few test.
pose b := G*(d+T*L*H/J).
have [bn strict le] := bound d v dn small wv.
have total : (mu U <= mu (U `&` ~` V) + mu (U `&` V))%E.
  apply: (measure_binary_cover mm)=> x ux.
  by case: (pselect (V x))=> vx; [right|left]; split.
have many : ((C*b)%:E < mu (U `&` V))%E.
  rewrite ltNge; apply/negP=> low.
  have cmp := le_trans total (leeD few low).
  by rewrite eq -EFinD lee_fin leNgt strict in cmp.
have cut : aer_linear_tests mu (U `&` V) a L b (J*s*Num.sqrt d).
  move=> p bd r h hp; have [f [z [hf hi]]] := test p bd r h hp.
  exists f,z; split=> //; apply: (le_trans _ hi).
  by apply: (measure_mono mm)=> y [[_ vy] bad]; split.
have [x [ok matches]] := select X mu _ a _ _ mm rm bn many cut.
exists x; split=> //.
rewrite -(mulrA D J s) -(mulrA D (J*s)).
apply: (le_trans _ (le_trans (leeD few matches) _)).
- apply: (measure_binary_cover mm)=> y [uy bad].
  case: (pselect (V y))=> vy; last by left; split.
  by right; split; [split|move=> close; apply: bad; split].
by rewrite -EFinD lee_fin.
Qed.
End MajoritySelection.
