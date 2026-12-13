module
public import Mathlib

/-!
# Iteration of a divisibility-counting function

Author and responsible maintainer: Kim Hutchison.
ChatGPT (GPT-6.2) was used for mathematical argument development, Lean proof
code generation and revision, and statement and proof review.
The motivating question and earlier congruence observations are credited to
Z. A. K., “Iteration of a primeness-measuring function,” MathOverflow 357963
(19 April 2020): https://mathoverflow.net/questions/357963.
This development excludes positive periodic orbits and proves a zero-or-divergence
dichotomy. It does not determine whether a divergent starting value exists or
the least such value.
-/
@[expose] public section
open Finset
open scoped BigOperators
namespace MRS13

def pairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range n).product (range n)).filter (fun ab => 1 < ab.1 ∧ 1 < ab.2 ∧ n ∣ ab.1 * ab.2)

def delta (n : ℕ) : ℕ := (pairs n).card

def allPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range n).product (range n)).filter (fun ab => n ∣ ab.1 * ab.2)

def row (n a : ℕ) : Finset ℕ := (range n).filter (fun b => n ∣ a*b)

theorem mem_pairs {n a b : ℕ} : (a,b) ∈ pairs n ↔
    a < n ∧ b < n ∧ 0 < a ∧ 0 < b ∧ n ∣ a*b := by
  unfold pairs
  constructor
  · intro h
    obtain ⟨hm,ha',hb',hd⟩ := Finset.mem_filter.mp h
    change 1 < a at ha'
    change 1 < b at hb'
    change n ∣ a*b at hd
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
    exact ⟨Finset.mem_range.mp ha,Finset.mem_range.mp hb,by omega,by omega,hd⟩
  · rintro ⟨ha,hb,ha',hb',hd⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha,Finset.mem_range.mpr hb⟩, ?_, ?_, hd⟩
    · by_contra h
      have e : a = 1 := by omega
      rw [e, one_mul] at hd
      exact (not_le_of_gt hb) (Nat.le_of_dvd hb' hd)
    · by_contra h
      have e : b = 1 := by omega
      rw [e, mul_one] at hd
      exact (not_le_of_gt ha) (Nat.le_of_dvd ha' hd)

theorem delta_zero : delta 0 = 0 := by simp [delta,pairs]

theorem dvd_row_iff {n a b : ℕ} (hn : 0 < n) :
    n ∣ a*b ↔ n / n.gcd a ∣ b := by
  let g := n.gcd a
  let u := n/g
  let v := a/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left a hn
  have eu : u*g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n a)
  have ev : v*g = a := Nat.div_mul_cancel (Nat.gcd_dvd_right n a)
  have hc : u.Coprime v := by
    change Nat.gcd (n/g) (a/g) = 1
    rw [Nat.gcd_div (Nat.gcd_dvd_left n a) (Nat.gcd_dvd_right n a)]
    exact Nat.div_self hg
  change n ∣ a*b ↔ u ∣ b
  constructor
  · rintro ⟨k,hk⟩
    have e : (v*b)*g = (u*k)*g := by
      calc
        (v*b)*g = (v*g)*b := by ring
        _ = a*b := by rw [ev]
        _ = n*k := hk
        _ = (u*k)*g := by rw [← eu]; ring
    exact hc.dvd_mul_left.mp ⟨k,mul_right_cancel₀ hg.ne' e⟩
  · rintro ⟨k,hk⟩
    refine ⟨v*k,?_⟩
    calc
      a*b = (v*g)*(u*k) := by rw [ev,← hk]
      _ = (u*g)*(v*k) := by ring
      _ = n*(v*k) := by rw [eu]

theorem row_card {n a : ℕ} (hn : 0 < n) : (row n a).card = n.gcd a := by
  let g := n.gcd a
  let u := n/g
  have hu : 0 < u := Nat.div_gcd_pos_of_pos_left a hn
  have eu : u*g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n a)
  have h : (range g).card = (row n a).card := by
    refine Finset.card_bij (fun j _ => u*j) ?_ ?_ ?_
    · intro j hj
      have hj' := mem_range.mp hj
      unfold row
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr ?_,(dvd_row_iff hn).mpr ⟨j,rfl⟩⟩
      calc
        u*j = j*u := Nat.mul_comm _ _
        _ < g*u := (mul_lt_mul_iff_left₀ hu).mpr hj'
        _ = u*g := Nat.mul_comm _ _
        _ = n := eu
    · intro i hi j hj e
      exact mul_left_cancel₀ hu.ne' e
    · intro b hb
      obtain ⟨hbRange,hbDvd⟩ := Finset.mem_filter.mp (show b ∈ (range n).filter (fun x => n ∣ a*x) from hb)
      have hb' : b < n ∧ n ∣ a*b := ⟨Finset.mem_range.mp hbRange,hbDvd⟩
      obtain ⟨j,hj⟩ := (dvd_row_iff hn).mp hb'.2
      change b = u*j at hj
      have hj' : j < g := by
        apply (mul_lt_mul_iff_left₀ hu).mp
        calc
          j*u = u*j := Nat.mul_comm _ _
          _ = b := hj.symm
          _ < n := hb'.1
          _ = u*g := eu.symm
          _ = g*u := Nat.mul_comm _ _
      exact ⟨j,mem_range.mpr hj',hj.symm⟩
  simpa [g] using h.symm

theorem full_card {n : ℕ} (hn : 0 < n) :
    (allPairs n).card = ∑ a ∈ range n, n.gcd a := by
  classical
  have hmap : ∀ p ∈ allPairs n, p.1 ∈ range n := by
    rintro ⟨a,b⟩ h
    change (a,b) ∈ ((range n).product (range n)).filter (fun ab => n ∣ ab.1 * ab.2) at h
    exact (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← row_card (a := a) hn]
  have h : (row n a).card = ((allPairs n).filter (fun p => p.1 = a)).card := by
    refine Finset.card_bij (fun b _ => (a,b)) ?_ ?_ ?_
    · intro b hb
      unfold row at hb
      obtain ⟨hbRange,hbDvd⟩ := Finset.mem_filter.mp hb
      apply Finset.mem_filter.mpr
      refine ⟨?_,rfl⟩
      unfold allPairs
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hbRange⟩,hbDvd⟩
    · intro b hb c hc h
      exact congrArg Prod.snd h
    · rintro ⟨x,y⟩ h
      obtain ⟨hm,hxa⟩ := Finset.mem_filter.mp h
      unfold allPairs at hm
      obtain ⟨hxy,hd⟩ := Finset.mem_filter.mp hm
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
      change x = a at hxa
      subst x
      refine ⟨y,?_,rfl⟩
      unfold row
      exact Finset.mem_filter.mpr ⟨hy,hd⟩
  exact h.symm

def axisA (n : ℕ) : Finset (ℕ × ℕ) := ({0} : Finset ℕ).product (range n)
def axisB (n : ℕ) : Finset (ℕ × ℕ) := ((range n).erase 0).product ({0} : Finset ℕ)

theorem axes_partition {n : ℕ} (hn : 0 < n) :
    allPairs n = (axisA n ∪ axisB n) ∪ pairs n := by
  ext ⟨a,b⟩
  unfold allPairs axisA axisB
  constructor
  · intro h
    obtain ⟨hm,hd⟩ := Finset.mem_filter.mp h
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
    by_cases ea : a = 0
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr ea,hb⟩))))
    by_cases eb : b = 0
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
        (Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨ea,ha⟩,Finset.mem_singleton.mpr eb⟩))))
    exact Finset.mem_union.mpr (Or.inr (mem_pairs.mpr
      ⟨Finset.mem_range.mp ha,Finset.mem_range.mp hb,by omega,by omega,hd⟩))
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
        have ea : a = 0 := Finset.mem_singleton.mp ha
        subst a
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hn,hb⟩,by simp⟩
      · obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
        have eb : b = 0 := Finset.mem_singleton.mp hb
        subst b
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_erase.mp ha).2,Finset.mem_range.mpr hn⟩,by simp⟩
    · obtain ⟨ha,hb,_,_,hd⟩ := mem_pairs.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha,Finset.mem_range.mpr hb⟩,hd⟩

theorem axes_card {n : ℕ} (hn : 0 < n) :
    (allPairs n).card = delta n + (2*n-1) := by
  classical
  have hab : Disjoint (axisA n) (axisB n) := by
    rw [Finset.disjoint_left]
    rintro ⟨a,b⟩ ha hb
    unfold axisA at ha
    unfold axisB at hb
    have ea : a = 0 := Finset.mem_singleton.mp (Finset.mem_product.mp ha).1
    have nea : a ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hb).1).1
    exact nea ea
  have hp : Disjoint (axisA n ∪ axisB n) (pairs n) := by
    rw [Finset.disjoint_left]
    rintro ⟨a,b⟩ ha hb
    obtain ⟨_,_,haPos,hbPos,_⟩ := mem_pairs.mp hb
    rcases Finset.mem_union.mp ha with hA | hB
    · unfold axisA at hA
      have ea : a = 0 := Finset.mem_singleton.mp (Finset.mem_product.mp hA).1
      omega
    · unfold axisB at hB
      have eb : b = 0 := Finset.mem_singleton.mp (Finset.mem_product.mp hB).2
      omega
  rw [axes_partition hn,Finset.card_union_of_disjoint hp,Finset.card_union_of_disjoint hab]
  have hA : (axisA n).card = n := by
    unfold axisA
    rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_singleton, Finset.card_range, one_mul]
  have hB : (axisB n).card = n - 1 := by
    unfold axisB
    have hzero : (0 : ℕ) ∈ range n := Finset.mem_range.mpr hn
    simp only [Finset.product_eq_sprod, Finset.card_product, Finset.card_singleton, mul_one]
    rw [Finset.card_erase_of_mem hzero, Finset.card_range]
  rw [hA,hB]
  unfold delta
  omega

theorem gcd_sum_divisors (n : ℕ) (hn : 0 < n) :
    (∑ a ∈ range n, n.gcd a) = ∑ d ∈ n.divisors, d * Nat.totient (n/d) := by
  classical
  have hmap : ∀ a ∈ range n, n.gcd a ∈ n.divisors := fun a _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n a,hn.ne'⟩
  calc
    _ = ∑ d ∈ n.divisors, ∑ a ∈ (range n).filter (fun a => n.gcd a = d), d :=
      (Finset.sum_fiberwise_of_maps_to' hmap (fun d : ℕ => d)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_const, nsmul_eq_mul, ← Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hd)]
      ac_rfl

-- Local definition avoids dependence on the separate arithmetic-function totient module name.
def phiAF : ArithmeticFunction ℕ := ⟨Nat.totient, Nat.totient_zero⟩
def gcdAF : ArithmeticFunction ℕ := ArithmeticFunction.id * phiAF

theorem gcdAF_mul : gcdAF.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_id.mul ⟨Nat.totient_one,fun h => Nat.totient_mul h⟩

theorem gcdAF_eq_sum (n : ℕ) : gcdAF n = ∑ d ∈ n.divisors, d * Nat.totient (n/d) := by
  rw [gcdAF,ArithmeticFunction.mul_apply]
  exact Nat.sum_divisorsAntidiagonal (fun x y => x * Nat.totient y)

theorem gcdAF_eq_sum' (n : ℕ) : gcdAF n = ∑ d ∈ n.divisors, (n/d) * Nat.totient d := by
  rw [gcdAF,ArithmeticFunction.mul_apply]
  exact Nat.sum_divisorsAntidiagonal' (fun x y => x * Nat.totient y)

theorem delta_gcdAF {n : ℕ} (hn : 0 < n) :
    delta n + (2*n-1) = gcdAF n := by
  rw [← axes_card hn,full_card hn,gcd_sum_divisors n hn,← gcdAF_eq_sum]

theorem gcdAF_prime_power {p : ℕ} (hp : p.Prime) (e : ℕ) :
    gcdAF (p^(e+1)) = p^(e+1)+(e+1)*p^e*(p-1) := by
  rw [gcdAF_eq_sum',Nat.sum_divisors_prime_pow hp,Finset.sum_range_succ']
  have hconst : ∀ j ∈ range (e+1),
      (p^(e+1) / p^(j+1)) * Nat.totient (p^(j+1)) = p^e*(p-1) := by
    intro j hj
    have hj' := mem_range.mp hj
    have ha : (j+1)+(e-j)=e+1 := by omega
    have hb : (e-j)+j=e := by omega
    have he : p^(j+1)*p^(e-j)=p^(e+1) := by rw [← pow_add,ha]
    have hdiv : p^(e+1)/p^(j+1)=p^(e-j) := by
      rw [← he,Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
    rw [hdiv,Nat.totient_prime_pow_succ hp,← mul_assoc,← pow_add,hb]
  rw [Finset.sum_congr rfl hconst]
  simp [nsmul_eq_mul] <;> ring

-- A scalable lower bound without expanding a large integer's factorization.
theorem divisor_lift (d t : ℕ) (hd : 0 < d) (ht : 0 < t) :
    t * delta d ≤ delta (d*t) := by
  classical
  let f : (ℕ × ℕ) × ℕ → ℕ × ℕ := fun x => (t*x.1.1,x.1.2+d*x.2)
  have hmap : Set.MapsTo f (↑((pairs d).product (range t)) : Set ((ℕ × ℕ) × ℕ))
      (↑(pairs (d*t)) : Set (ℕ × ℕ)) := by
    rintro ⟨⟨a,b⟩,j⟩ hx
    have hh := mem_product.mp (show ((a,b),j) ∈ (pairs d).product (range t) from hx)
    obtain ⟨ha,hb,ha0,hb0,hab⟩ := mem_pairs.mp hh.1
    have hj := mem_range.mp hh.2
    change (t*a,b+d*j) ∈ pairs (d*t)
    apply mem_pairs.mpr
    refine ⟨?_,?_,by positivity,by omega,?_⟩
    · nlinarith [mul_pos ht (show 0 < d-a by omega),Nat.sub_add_cancel ha.le]
    · have h : b+d*j < d+d*j := by omega
      calc
        b+d*j < d+d*j := h
        _ = d*(j+1) := by ring
        _ ≤ d*t := Nat.mul_le_mul_left d (by omega)
    · obtain ⟨k,hk⟩ := hab
      exact ⟨k+a*j,by rw [mul_add]; calc
        t*a*b + t*a*(d*j) = t*(a*b)+t*a*(d*j) := by ring
        _ = d*t*(k+a*j) := by rw [hk]; ring⟩
  have hinj : Set.InjOn f (↑((pairs d).product (range t)) : Set ((ℕ × ℕ) × ℕ)) := by
    rintro ⟨⟨a,b⟩,j⟩ hx ⟨⟨a',b'⟩,j'⟩ hy he
    have hb := (mem_pairs.mp (mem_product.mp (show ((a,b),j) ∈ (pairs d).product (range t) from hx)).1).2.1
    have hb' := (mem_pairs.mp (mem_product.mp (show ((a',b'),j') ∈ (pairs d).product (range t) from hy)).1).2.1
    have h1 : t*a=t*a' := congrArg Prod.fst he
    have h2 : b+d*j=b'+d*j' := congrArg Prod.snd he
    have ea : a=a' := mul_left_cancel₀ ht.ne' h1
    have eb : b=b' := by
      have hm := congrArg (fun x : ℕ => x % d) h2
      simpa [Nat.add_mod,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hb'] using hm
    have ej : j=j' := by
      rw [eb] at h2
      exact mul_left_cancel₀ hd.ne' (Nat.add_left_cancel h2)
    simp [ea,eb,ej]
  have h := Finset.card_le_card_of_injOn f hmap hinj
  simpa [delta,mul_comm] using h

-- Quarter-turn argument for the exact positive-index mod-four identity.
def rot (n : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.2,n-p.1)
def unrot (n : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (n-p.2,p.1)

theorem rot_mem {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ pairs n) : rot n p ∈ pairs n := by
  rcases p with ⟨a,b⟩
  obtain ⟨ha,hb,ha0,hb0,hd⟩ := mem_pairs.mp hp
  apply mem_pairs.mpr
  refine ⟨hb,by omega,hb0,by omega,?_⟩
  change n ∣ b*(n-a)
  rw [Nat.mul_sub_left_distrib]
  exact Nat.dvd_sub (Nat.dvd_mul_left n b) (by simpa [mul_comm] using hd)

theorem unrot_mem {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ pairs n) : unrot n p ∈ pairs n := by
  rcases p with ⟨a,b⟩
  obtain ⟨ha,hb,ha0,hb0,hd⟩ := mem_pairs.mp hp
  apply mem_pairs.mpr
  refine ⟨by omega,ha,by omega,ha0,?_⟩
  change n ∣ (n-b)*a
  rw [mul_comm, Nat.mul_sub_left_distrib]
  exact Nat.dvd_sub (Nat.dvd_mul_left n a) hd

theorem rot_unrot {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ pairs n) : rot n (unrot n p) = p := by
  rcases p with ⟨a,b⟩
  obtain ⟨ha,hb,_,_,_⟩ := mem_pairs.mp hp
  simp [rot,unrot,Nat.sub_sub_self hb.le]

theorem unrot_rot {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ pairs n) : unrot n (rot n p) = p := by
  rcases p with ⟨a,b⟩
  obtain ⟨ha,hb,_,_,_⟩ := mem_pairs.mp hp
  simp [rot,unrot,Nat.sub_sub_self ha.le]

-- Each noncentral pair lies in one half-open sector; these cycle under rot.
def sector (n : ℕ) (p : ℕ × ℕ) : ℕ :=
  if 2*p.1 < n ∧ 2*p.2 ≤ n then 0 else
  if 2*p.1 ≤ n ∧ n < 2*p.2 then 1 else
  if n < 2*p.1 ∧ n ≤ 2*p.2 then 2 else
  if n ≤ 2*p.1 ∧ 2*p.2 < n then 3 else 4

theorem sector_le (n : ℕ) (p : ℕ × ℕ) : sector n p ≤ 4 := by
  unfold sector
  split_ifs <;> omega

theorem sector_center (n : ℕ) (p : ℕ × ℕ) :
    sector n p = 4 ↔ 2*p.1=n ∧ 2*p.2=n := by
  rcases p with ⟨a,b⟩
  rcases lt_trichotomy (2*a) n with haL | haE | haG <;>
    rcases lt_trichotomy (2*b) n with hbL | hbE | hbG
  · have hc0 : 2*a < n ∧ 2*b ≤ n := ⟨by omega,by omega⟩
    simp only [sector, Prod.fst, Prod.snd, if_pos hc0]
    constructor
    · intro h
      omega
    · rintro ⟨ha0,hb0⟩
      omega
  · have hc0 : 2*a < n ∧ 2*b ≤ n := ⟨by omega,by omega⟩
    simp only [sector, Prod.fst, Prod.snd, if_pos hc0]
    constructor
    · intro h
      omega
    · rintro ⟨ha0,hb0⟩
      omega
  · have hc0 : ¬ (2*a < n ∧ 2*b ≤ n) := by rintro ⟨h1,h2⟩; omega
    have hc1 : 2*a ≤ n ∧ n < 2*b := ⟨by omega,by omega⟩
    simp only [sector, Prod.fst, Prod.snd, if_neg hc0, if_pos hc1]
    constructor
    · intro h
      omega
    · rintro ⟨ha0,hb0⟩
      omega
  · have hc0 : ¬ (2*a < n ∧ 2*b ≤ n) := by rintro ⟨h1,h2⟩; omega
    have hc1 : ¬ (2*a ≤ n ∧ n < 2*b) := by rintro ⟨h1,h2⟩; omega
    have hc2 : ¬ (n < 2*a ∧ n ≤ 2*b) := by rintro ⟨h1,h2⟩; omega
    have hc3 : n ≤ 2*a ∧ 2*b < n := ⟨by omega,by omega⟩
    simp only [sector, Prod.fst, Prod.snd, if_neg hc0, if_neg hc1, if_neg hc2, if_pos hc3]
    constructor
    · intro h
      omega
    · rintro ⟨ha0,hb0⟩
      omega
  · have hc0 : ¬ (2*a < n ∧ 2*b ≤ n) := by rintro ⟨h1,h2⟩; omega
    have hc1 : ¬ (2*a ≤ n ∧ n < 2*b) := by rintro ⟨h1,h2⟩; omega
    have hc2 : ¬ (n < 2*a ∧ n ≤ 2*b) := by rintro ⟨h1,h2⟩; omega
    have hc3 : ¬ (n ≤ 2*a ∧ 2*b < n) := by rintro ⟨h1,h2⟩; omega
    simp only [sector, Prod.fst, Prod.snd, if_neg hc0, if_neg hc1, if_neg hc2, if_neg hc3]
    constructor
    · intro _
      exact ⟨haE,hbE⟩
    · intro _
      exact True.intro
  · have hc0 : ¬ (2*a < n ∧ 2*b ≤ n) := by rintro ⟨h1,h2⟩; omega
    have hc1 : 2*a ≤ n ∧ n < 2*b := ⟨by omega,by omega⟩
    simp only [sector, Prod.fst, Prod.snd, if_neg hc0, if_pos hc1]
    constructor
    · intro h
      omega
    · rintro ⟨ha0,hb0⟩
      omega
  · have hc0 : ¬ (2*a < n ∧ 2*b ≤ n) := by rintro ⟨h1,h2⟩; omega
    have hc1 : ¬ (2*a ≤ n ∧ n < 2*b) := by rintro ⟨h1,h2⟩; omega
    have hc2 : ¬ (n < 2*a ∧ n ≤ 2*b) := by rintro ⟨h1,h2⟩; omega
    have hc3 : n ≤ 2*a ∧ 2*b < n := ⟨by omega,by omega⟩
    simp only [sector, Prod.fst, Prod.snd, if_neg hc0, if_neg hc1, if_neg hc2, if_pos hc3]
    constructor
    · intro h
      omega
    · rintro ⟨ha0,hb0⟩
      omega
  · have hc0 : ¬ (2*a < n ∧ 2*b ≤ n) := by rintro ⟨h1,h2⟩; omega
    have hc1 : ¬ (2*a ≤ n ∧ n < 2*b) := by rintro ⟨h1,h2⟩; omega
    have hc2 : n < 2*a ∧ n ≤ 2*b := ⟨by omega,by omega⟩
    simp only [sector, Prod.fst, Prod.snd, if_neg hc0, if_neg hc1, if_pos hc2]
    constructor
    · intro h
      omega
    · rintro ⟨ha0,hb0⟩
      omega
  · have hc0 : ¬ (2*a < n ∧ 2*b ≤ n) := by rintro ⟨h1,h2⟩; omega
    have hc1 : ¬ (2*a ≤ n ∧ n < 2*b) := by rintro ⟨h1,h2⟩; omega
    have hc2 : n < 2*a ∧ n ≤ 2*b := ⟨by omega,by omega⟩
    simp only [sector, Prod.fst, Prod.snd, if_neg hc0, if_neg hc1, if_pos hc2]
    constructor
    · intro h
      omega
    · rintro ⟨ha0,hb0⟩
      omega


theorem sector_rot {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ pairs n) :
    sector n (rot n p) = if sector n p = 4 then 4 else (sector n p+1)%4 := by
  rcases p with ⟨a,b⟩
  obtain ⟨ha,hb,_,_,_⟩ := mem_pairs.mp hp
  rcases lt_trichotomy (2*a) n with haL | haE | haG <;>
    rcases lt_trichotomy (2*b) n with hbL | hbE | hbG
  · have hc0 : 2*a < n ∧ 2*b ≤ n := ⟨by omega,by omega⟩
    have hr0 : ¬ (2*b < n ∧ 2*(n-a) ≤ n) := by rintro ⟨h1,h2⟩; omega
    have hr1 : 2*b ≤ n ∧ n < 2*(n-a) := ⟨by omega,by omega⟩
    have hs : sector n (a,b) = 0 := by
      change (if 2*a < n ∧ 2*b ≤ n then 0 else if 2*a ≤ n ∧ n < 2*b then 1 else if n < 2*a ∧ n ≤ 2*b then 2 else if n ≤ 2*a ∧ 2*b < n then 3 else 4) = 0
      rw [if_pos hc0]
    have hr : sector n (b,n-a) = 1 := by
      change (if 2*b < n ∧ 2*(n-a) ≤ n then 0 else if 2*b ≤ n ∧ n < 2*(n-a) then 1 else if n < 2*b ∧ n ≤ 2*(n-a) then 2 else if n ≤ 2*b ∧ 2*(n-a) < n then 3 else 4) = 1
      rw [if_neg hr0, if_pos hr1]
    change sector n (b,n-a) = if sector n (a,b) = 4 then 4 else (sector n (a,b)+1)%4
    rw [hr, hs] <;> decide
  · have hc0 : 2*a < n ∧ 2*b ≤ n := ⟨by omega,by omega⟩
    have hr0 : ¬ (2*b < n ∧ 2*(n-a) ≤ n) := by rintro ⟨h1,h2⟩; omega
    have hr1 : 2*b ≤ n ∧ n < 2*(n-a) := ⟨by omega,by omega⟩
    have hs : sector n (a,b) = 0 := by
      change (if 2*a < n ∧ 2*b ≤ n then 0 else if 2*a ≤ n ∧ n < 2*b then 1 else if n < 2*a ∧ n ≤ 2*b then 2 else if n ≤ 2*a ∧ 2*b < n then 3 else 4) = 0
      rw [if_pos hc0]
    have hr : sector n (b,n-a) = 1 := by
      change (if 2*b < n ∧ 2*(n-a) ≤ n then 0 else if 2*b ≤ n ∧ n < 2*(n-a) then 1 else if n < 2*b ∧ n ≤ 2*(n-a) then 2 else if n ≤ 2*b ∧ 2*(n-a) < n then 3 else 4) = 1
      rw [if_neg hr0, if_pos hr1]
    change sector n (b,n-a) = if sector n (a,b) = 4 then 4 else (sector n (a,b)+1)%4
    rw [hr, hs] <;> decide
  · have hc0 : ¬ (2*a < n ∧ 2*b ≤ n) := by rintro ⟨h1,h2⟩; omega
    have hc1 : 2*a ≤ n ∧ n < 2*b := ⟨by omega,by omega⟩
    have hr0 : ¬ (2*b < n ∧ 2*(n-a) ≤ n) := by rintro ⟨h1,h2⟩; omega
    have hr1 : ¬ (2*b ≤ n ∧ n < 2*(n-a)) := by rintro ⟨h1,h2⟩; omega
    have hr2 : n < 2*b ∧ n ≤ 2*(n-a) := ⟨by omega,by omega⟩
    have hs : sector n (a,b) = 1 := by
      change (if 2*a < n ∧ 2*b ≤ n then 0 else if 2*a ≤ n ∧ n < 2*b then 1 else if n < 2*a ∧ n ≤ 2*b then 2 else if n ≤ 2*a ∧ 2*b < n then 3 else 4) = 1
      rw [if_neg hc0, if_pos hc1]
    have hr : sector n (b,n-a) = 2 := by
      change (if 2*b < n ∧ 2*(n-a) ≤ n then 0 else if 2*b ≤ n ∧ n < 2*(n-a) then 1 else if n < 2*b ∧ n ≤ 2*(n-a) then 2 else if n ≤ 2*b ∧ 2*(n-a) < n then 3 else 4) = 2
      rw [if_neg hr0, if_neg hr1, if_pos hr2]
    change sector n (b,n-a) = if sector n (a,b) = 4 then 4 else (sector n (a,b)+1)%4
    rw [hr, hs] <;> decide
  · have hc0 : ¬ (2*a < n ∧ 2*b ≤ n) := by rintro ⟨h1,h2⟩; omega
    have hc1 : ¬ (2*a ≤ n ∧ n < 2*b) := by rintro ⟨h1,h2⟩; omega
    have hc2 : ¬ (n < 2*a ∧ n ≤ 2*b) := by rintro ⟨h1,h2⟩; omega
    have hc3 : n ≤ 2*a ∧ 2*b < n := ⟨by omega,by omega⟩
    have hr0 : 2*b < n ∧ 2*(n-a) ≤ n := ⟨by omega,by omega⟩
    have hs : sector n (a,b) = 3 := by
      change (if 2*a < n ∧ 2*b ≤ n then 0 else if 2*a ≤ n ∧ n < 2*b then 1 else if n < 2*a ∧ n ≤ 2*b then 2 else if n ≤ 2*a ∧ 2*b < n then 3 else 4) = 3
      rw [if_neg hc0, if_neg hc1, if_neg hc2, if_pos hc3]
    have hr : sector n (b,n-a) = 0 := by
      change (if 2*b < n ∧ 2*(n-a) ≤ n then 0 else if 2*b ≤ n ∧ n < 2*(n-a) then 1 else if n < 2*b ∧ n ≤ 2*(n-a) then 2 else if n ≤ 2*b ∧ 2*(n-a) < n then 3 else 4) = 0
      rw [if_pos hr0]
    change sector n (b,n-a) = if sector n (a,b) = 4 then 4 else (sector n (a,b)+1)%4
    rw [hr, hs] <;> decide
  · have hc0 : ¬ (2*a < n ∧ 2*b ≤ n) := by rintro ⟨h1,h2⟩; omega
    have hc1 : ¬ (2*a ≤ n ∧ n < 2*b) := by rintro ⟨h1,h2⟩; omega
    have hc2 : ¬ (n < 2*a ∧ n ≤ 2*b) := by rintro ⟨h1,h2⟩; omega
    have hc3 : ¬ (n ≤ 2*a ∧ 2*b < n) := by rintro ⟨h1,h2⟩; omega
    have hr0 : ¬ (2*b < n ∧ 2*(n-a) ≤ n) := by rintro ⟨h1,h2⟩; omega
    have hr1 : ¬ (2*b ≤ n ∧ n < 2*(n-a)) := by rintro ⟨h1,h2⟩; omega
    have hr2 : ¬ (n < 2*b ∧ n ≤ 2*(n-a)) := by rintro ⟨h1,h2⟩; omega
    have hr3 : ¬ (n ≤ 2*b ∧ 2*(n-a) < n) := by rintro ⟨h1,h2⟩; omega
    have hs : sector n (a,b) = 4 := by
      change (if 2*a < n ∧ 2*b ≤ n then 0 else if 2*a ≤ n ∧ n < 2*b then 1 else if n < 2*a ∧ n ≤ 2*b then 2 else if n ≤ 2*a ∧ 2*b < n then 3 else 4) = 4
      rw [if_neg hc0, if_neg hc1, if_neg hc2, if_neg hc3]
    have hr : sector n (b,n-a) = 4 := by
      change (if 2*b < n ∧ 2*(n-a) ≤ n then 0 else if 2*b ≤ n ∧ n < 2*(n-a) then 1 else if n < 2*b ∧ n ≤ 2*(n-a) then 2 else if n ≤ 2*b ∧ 2*(n-a) < n then 3 else 4) = 4
      rw [if_neg hr0, if_neg hr1, if_neg hr2, if_neg hr3]
    change sector n (b,n-a) = if sector n (a,b) = 4 then 4 else (sector n (a,b)+1)%4
    rw [hr, hs] <;> decide
  · have hc0 : ¬ (2*a < n ∧ 2*b ≤ n) := by rintro ⟨h1,h2⟩; omega
    have hc1 : 2*a ≤ n ∧ n < 2*b := ⟨by omega,by omega⟩
    have hr0 : ¬ (2*b < n ∧ 2*(n-a) ≤ n) := by rintro ⟨h1,h2⟩; omega
    have hr1 : ¬ (2*b ≤ n ∧ n < 2*(n-a)) := by rintro ⟨h1,h2⟩; omega
    have hr2 : n < 2*b ∧ n ≤ 2*(n-a) := ⟨by omega,by omega⟩
    have hs : sector n (a,b) = 1 := by
      change (if 2*a < n ∧ 2*b ≤ n then 0 else if 2*a ≤ n ∧ n < 2*b then 1 else if n < 2*a ∧ n ≤ 2*b then 2 else if n ≤ 2*a ∧ 2*b < n then 3 else 4) = 1
      rw [if_neg hc0, if_pos hc1]
    have hr : sector n (b,n-a) = 2 := by
      change (if 2*b < n ∧ 2*(n-a) ≤ n then 0 else if 2*b ≤ n ∧ n < 2*(n-a) then 1 else if n < 2*b ∧ n ≤ 2*(n-a) then 2 else if n ≤ 2*b ∧ 2*(n-a) < n then 3 else 4) = 2
      rw [if_neg hr0, if_neg hr1, if_pos hr2]
    change sector n (b,n-a) = if sector n (a,b) = 4 then 4 else (sector n (a,b)+1)%4
    rw [hr, hs] <;> decide
  · have hc0 : ¬ (2*a < n ∧ 2*b ≤ n) := by rintro ⟨h1,h2⟩; omega
    have hc1 : ¬ (2*a ≤ n ∧ n < 2*b) := by rintro ⟨h1,h2⟩; omega
    have hc2 : ¬ (n < 2*a ∧ n ≤ 2*b) := by rintro ⟨h1,h2⟩; omega
    have hc3 : n ≤ 2*a ∧ 2*b < n := ⟨by omega,by omega⟩
    have hr0 : 2*b < n ∧ 2*(n-a) ≤ n := ⟨by omega,by omega⟩
    have hs : sector n (a,b) = 3 := by
      change (if 2*a < n ∧ 2*b ≤ n then 0 else if 2*a ≤ n ∧ n < 2*b then 1 else if n < 2*a ∧ n ≤ 2*b then 2 else if n ≤ 2*a ∧ 2*b < n then 3 else 4) = 3
      rw [if_neg hc0, if_neg hc1, if_neg hc2, if_pos hc3]
    have hr : sector n (b,n-a) = 0 := by
      change (if 2*b < n ∧ 2*(n-a) ≤ n then 0 else if 2*b ≤ n ∧ n < 2*(n-a) then 1 else if n < 2*b ∧ n ≤ 2*(n-a) then 2 else if n ≤ 2*b ∧ 2*(n-a) < n then 3 else 4) = 0
      rw [if_pos hr0]
    change sector n (b,n-a) = if sector n (a,b) = 4 then 4 else (sector n (a,b)+1)%4
    rw [hr, hs] <;> decide
  · have hc0 : ¬ (2*a < n ∧ 2*b ≤ n) := by rintro ⟨h1,h2⟩; omega
    have hc1 : ¬ (2*a ≤ n ∧ n < 2*b) := by rintro ⟨h1,h2⟩; omega
    have hc2 : n < 2*a ∧ n ≤ 2*b := ⟨by omega,by omega⟩
    have hr0 : ¬ (2*b < n ∧ 2*(n-a) ≤ n) := by rintro ⟨h1,h2⟩; omega
    have hr1 : ¬ (2*b ≤ n ∧ n < 2*(n-a)) := by rintro ⟨h1,h2⟩; omega
    have hr2 : ¬ (n < 2*b ∧ n ≤ 2*(n-a)) := by rintro ⟨h1,h2⟩; omega
    have hr3 : n ≤ 2*b ∧ 2*(n-a) < n := ⟨by omega,by omega⟩
    have hs : sector n (a,b) = 2 := by
      change (if 2*a < n ∧ 2*b ≤ n then 0 else if 2*a ≤ n ∧ n < 2*b then 1 else if n < 2*a ∧ n ≤ 2*b then 2 else if n ≤ 2*a ∧ 2*b < n then 3 else 4) = 2
      rw [if_neg hc0, if_neg hc1, if_pos hc2]
    have hr : sector n (b,n-a) = 3 := by
      change (if 2*b < n ∧ 2*(n-a) ≤ n then 0 else if 2*b ≤ n ∧ n < 2*(n-a) then 1 else if n < 2*b ∧ n ≤ 2*(n-a) then 2 else if n ≤ 2*b ∧ 2*(n-a) < n then 3 else 4) = 3
      rw [if_neg hr0, if_neg hr1, if_neg hr2, if_pos hr3]
    change sector n (b,n-a) = if sector n (a,b) = 4 then 4 else (sector n (a,b)+1)%4
    rw [hr, hs] <;> decide
  · have hc0 : ¬ (2*a < n ∧ 2*b ≤ n) := by rintro ⟨h1,h2⟩; omega
    have hc1 : ¬ (2*a ≤ n ∧ n < 2*b) := by rintro ⟨h1,h2⟩; omega
    have hc2 : n < 2*a ∧ n ≤ 2*b := ⟨by omega,by omega⟩
    have hr0 : ¬ (2*b < n ∧ 2*(n-a) ≤ n) := by rintro ⟨h1,h2⟩; omega
    have hr1 : ¬ (2*b ≤ n ∧ n < 2*(n-a)) := by rintro ⟨h1,h2⟩; omega
    have hr2 : ¬ (n < 2*b ∧ n ≤ 2*(n-a)) := by rintro ⟨h1,h2⟩; omega
    have hr3 : n ≤ 2*b ∧ 2*(n-a) < n := ⟨by omega,by omega⟩
    have hs : sector n (a,b) = 2 := by
      change (if 2*a < n ∧ 2*b ≤ n then 0 else if 2*a ≤ n ∧ n < 2*b then 1 else if n < 2*a ∧ n ≤ 2*b then 2 else if n ≤ 2*a ∧ 2*b < n then 3 else 4) = 2
      rw [if_neg hc0, if_neg hc1, if_pos hc2]
    have hr : sector n (b,n-a) = 3 := by
      change (if 2*b < n ∧ 2*(n-a) ≤ n then 0 else if 2*b ≤ n ∧ n < 2*(n-a) then 1 else if n < 2*b ∧ n ≤ 2*(n-a) then 2 else if n ≤ 2*b ∧ 2*(n-a) < n then 3 else 4) = 3
      rw [if_neg hr0, if_neg hr1, if_neg hr2, if_pos hr3]
    change sector n (b,n-a) = if sector n (a,b) = 4 then 4 else (sector n (a,b)+1)%4
    rw [hr, hs] <;> decide

def fiber (n i : ℕ) := (pairs n).filter (fun p => sector n p=i)

theorem fiber_step (n i : ℕ) (hi : i < 4) :
    (fiber n i).card = (fiber n ((i+1)%4)).card := by
  refine Finset.card_nbij' (rot n) (unrot n) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp',hs⟩ := mem_filter.mp (show p ∈ fiber n i from hp)
    apply mem_filter.mpr
    refine ⟨rot_mem hp',?_⟩
    rw [sector_rot hp',hs,if_neg (by omega)]
  · intro p hp
    obtain ⟨hp',hs⟩ := mem_filter.mp (show p ∈ fiber n ((i+1)%4) from hp)
    have hu := unrot_mem hp'
    have hr := sector_rot hu
    rw [rot_unrot hp',hs] at hr
    have hb := sector_le n (unrot n p)
    have he : sector n (unrot n p)=i := by split_ifs at hr <;> omega
    exact mem_filter.mpr ⟨hu,he⟩
  · intro p hp
    exact unrot_rot (mem_filter.mp (show p ∈ fiber n i from hp)).1
  · intro p hp
    exact rot_unrot (mem_filter.mp (show p ∈ fiber n ((i+1)%4) from hp)).1

theorem fiber_center_card {n : ℕ} (hn : 0<n) :
    (fiber n 4).card = if 4 ∣ n then 1 else 0 := by
  classical
  by_cases h4 : 4 ∣ n
  · obtain ⟨t,ht⟩ := h4
    have ht0 : 0<t := by omega
    have e : fiber n 4 = {(2*t,2*t)} := by
      ext ⟨a,b⟩
      unfold fiber
      constructor
      · intro h
        obtain ⟨hp,hs⟩ := Finset.mem_filter.mp h
        obtain ⟨hca,hcb⟩ := (sector_center n (a,b)).mp hs
        change 2*a = n at hca
        change 2*b = n at hcb
        have ea : a = 2*t := by omega
        have eb : b = 2*t := by omega
        exact Finset.mem_singleton.mpr (by rw [ea,eb])
      · intro h
        have hEq : (a,b) = (2*t,2*t) := Finset.mem_singleton.mp h
        have ea : a = 2*t := congrArg Prod.fst hEq
        have eb : b = 2*t := congrArg Prod.snd hEq
        subst a
        subst b
        apply Finset.mem_filter.mpr
        constructor
        · apply mem_pairs.mpr
          refine ⟨by omega,by omega,by omega,by omega,?_⟩
          exact ⟨t,by rw [ht]; ring⟩
        · exact (sector_center n (2*t,2*t)).mpr ⟨by omega,by omega⟩
    rw [e,if_pos ⟨t,ht⟩,Finset.card_singleton]
  · have e : fiber n 4 = ∅ := by
      ext ⟨a,b⟩
      unfold fiber
      constructor
      · intro h
        obtain ⟨hp,hs⟩ := Finset.mem_filter.mp h
        obtain ⟨ha,hb,ha0,hb0,hd⟩ := mem_pairs.mp hp
        obtain ⟨hca,hcb⟩ := (sector_center n (a,b)).mp hs
        change 2*a=n at hca
        change 2*b=n at hcb
        obtain ⟨k,hk⟩ := hd
        have eb : b=a := by omega
        have hmul : a*a=a*(2*k) := by
          calc
            a*a = a*b := by rw [eb]
            _ = n*k := hk
            _ = a*(2*k) := by rw [← hca]; ring
        have ea : a=2*k := mul_left_cancel₀ ha0.ne' hmul
        exact (h4 ⟨k,by omega⟩).elim
      · intro h
        have hf : False := by simpa using h
        exact hf.elim
    simp [e,h4]

theorem delta_mod_four {n : ℕ} (hn : 0<n) :
    delta n % 4 = if 4 ∣ n then 1 else 0 := by
  have hmap : ∀ p ∈ pairs n, sector n p ∈ range 5 := fun p _ =>
    mem_range.mpr (by have := sector_le n p; omega)
  have h := Finset.card_eq_sum_card_fiberwise hmap
  change delta n = ∑ i ∈ range 5, (fiber n i).card at h
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at h
  have h0 := fiber_step n 0 (by decide)
  have h1 := fiber_step n 1 (by decide)
  have h2 := fiber_step n 2 (by decide)
  norm_num at h0 h1 h2
  have hc := fiber_center_card hn
  split_ifs at hc ⊢ <;> omega

-- Factor-witness classification avoids a general normalized rational product formalization.
theorem factor_shape {n : ℕ} (hn : 1<n) :
    (∃ p, p.Prime ∧ n=p) ∨
    (∃ p, p.Prime ∧ n=p^2) ∨
    (∃ p, p.Prime ∧ p^3 ∣ n) ∨
    (∃ p q, p.Prime ∧ q.Prime ∧ p≠q ∧ p*q ∣ n) := by
  obtain ⟨p,hp,r,hr⟩ := Nat.exists_prime_and_dvd (show n≠1 by omega)
  have hp0 := hp.pos
  have hr0 : 0<r := by by_contra! h; simp [show r=0 by omega] at hr; omega
  by_cases er : r=1
  · exact Or.inl ⟨p,hp,by simpa [er] using hr⟩
  obtain ⟨q,hq,s,hs⟩ := Nat.exists_prime_and_dvd er
  by_cases epq : p=q
  · subst q
    have hs0 : 0<s := by by_contra! h; simp [show s=0 by omega] at hs; omega
    by_cases es : s=1
    · exact Or.inr (Or.inl ⟨p,hp,by rw [hr,hs,es]; ring⟩)
    obtain ⟨u,hu,t,ht⟩ := Nat.exists_prime_and_dvd es
    by_cases epu : p=u
    · subst u
      exact Or.inr (Or.inr (Or.inl ⟨p,hp,t,by rw [hr,hs,ht]; ring⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨p,u,hp,hu,epu,p*t,by rw [hr,hs,ht]; ring⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨p,q,hp,hq,epq,s,by rw [hr,hs]; ring⟩))

theorem odd_prime_or_two_power (k s : ℕ) (hs : 2^k ≤ s) :
    2^k ∣ s ∨ ∃ q, q.Prime ∧ 3≤q ∧ q∣s := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    by_cases he : 2 ∣ s
    · obtain ⟨t,ht⟩ := he
      have ht' : 2^k ≤ t := by rw [pow_succ,ht] at hs; omega
      rcases ih t ht' with ⟨u,hu⟩ | ⟨q,hq,hq3,hqd⟩
      · exact Or.inl ⟨u,by rw [ht,hu,pow_succ]; ring⟩
      · exact Or.inr ⟨q,hq,hq3,by rw [ht]; exact dvd_mul_of_dvd_right hqd 2⟩
    · have hh : s≠1 := by
        have hpow : 0<2^k := by positivity
        rw [pow_succ] at hs
        omega
      obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hh
      have hq2 := hq.two_le
      have hne : q≠2 := by intro e; exact he (e ▸ hqd)
      exact Or.inr ⟨q,hq,by omega,hqd⟩

-- Exact base values derived from the arithmetic function, rather than orbit search.
theorem delta_prime {p : ℕ} (hp : p.Prime) : delta p=0 := by
  have hp2 := hp.two_le
  have h := delta_gcdAF hp.pos
  have h' := gcdAF_prime_power hp 0
  simp at h'
  omega

theorem delta_prime_square {p : ℕ} (hp : p.Prime) : delta (p^2)=(p-1)^2 := by
  have h := delta_gcdAF (n:=p^2) (pow_pos hp.pos 2)
  have he := gcdAF_prime_power hp 1
  norm_num at he
  rw [he] at h
  have hp2 := hp.two_le
  have hsub : p-1+1=p := by omega
  have ha : 2*p^2-1+1=2*p^2 := by have := pow_pos hp.pos 2; omega
  nlinarith

theorem prime_cube_growth {p : ℕ} (hp : p.Prime) (h3 : 3≤p) : p^3 < delta (p^3) := by
  have h := delta_gcdAF (n:=p^3) (pow_pos hp.pos 3)
  have he := gcdAF_prime_power hp 2
  norm_num at he
  rw [he] at h
  have hsub : p-1+1=p := by omega
  have hmul : 3*p^2 ≤ p^3 := by
    calc
      3*p^2 ≤ p*p^2 := Nat.mul_le_mul_right _ h3
      _ = p^3 := by ring
  have ha : 2*p^3-1+1=2*p^3 := by have := pow_pos hp.pos 3; omega
  nlinarith

theorem distinct_primes_growth {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3≤p) (hq3 : 3≤q) (hne : p≠q) (hpodd : p%2=1) (hqodd : q%2=1) :
    p*q < delta (p*q) := by
  have h := delta_gcdAF (n:=p*q) (Nat.mul_pos hp.pos hq.pos)
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hne
  rw [gcdAF_mul.map_mul_of_coprime hcop] at h
  have ep := gcdAF_prime_power hp 0
  have eq := gcdAF_prime_power hq 0
  simp at ep eq
  rw [ep,eq] at h
  have hps : p-1+1=p := by omega
  have hqs : q-1+1=q := by omega
  have ha : 2*(p*q)-1+1=2*(p*q) := by have := Nat.mul_pos hp.pos hq.pos; omega
  have hcase : 5≤p ∨ 5≤q := by omega
  rcases hcase with hp5 | hq5
  · have hmul : 0 ≤ (p-5)*(q-3) := Nat.zero_le _
    have hp5' : p-5+5=p := by omega
    have hq3' : q-3+3=q := by omega
    nlinarith
  · have hmul : 0 ≤ (p-3)*(q-5) := Nat.zero_le _
    have hp3' : p-3+3=p := by omega
    have hq5' : q-5+5=q := by omega
    nlinarith

theorem lift_growth {d n : ℕ} (hd : 0<d) (hn : 0<n) (hdiv : d∣n)
    (hg : d<delta d) : n<delta n := by
  obtain ⟨t,rfl⟩ := hdiv
  have ht : 0<t := by by_contra! h; simp [show t=0 by omega] at hn
  have h := divisor_lift d t hd ht
  exact lt_of_lt_of_le (by simpa [mul_comm] using (mul_lt_mul_iff_left₀ ht).mpr hg) h

theorem lift_double_growth {d n : ℕ} (hd : 0<d) (hn : 0<n) (hdiv : d∣n)
    (hg : 2*d<delta d) : 2*n<delta n := by
  obtain ⟨t,rfl⟩ := hdiv
  have ht : 0<t := by by_contra! h; simp [show t=0 by omega] at hn
  have h := divisor_lift d t hd ht
  have h' : (2*d)*t < delta d*t := (mul_lt_mul_iff_left₀ ht).mpr hg
  calc
    2*(d*t) = (2*d)*t := by ring
    _ < delta d*t := h'
    _ = t*delta d := Nat.mul_comm _ _
    _ ≤ delta (d*t) := h

theorem four_prime_growth {q : ℕ} (hq : q.Prime) (h3 : 3≤q) :
    4*q < delta (4*q) := by
  have h2 : Nat.Prime 2 := by decide
  have hc : (2:ℕ).Coprime q := (Nat.coprime_primes h2 hq).mpr (by omega)
  have hc4 : (4:ℕ).Coprime q := by simpa using hc.pow_left 2
  have h := delta_gcdAF (n:=4*q) (by positivity)
  rw [gcdAF_mul.map_mul_of_coprime hc4] at h
  have e4 : gcdAF 4=8 := by simpa using gcdAF_prime_power h2 1
  have eq := gcdAF_prime_power hq 0
  simp at eq
  rw [e4,eq] at h
  have hs : q-1+1=q := by omega
  omega

theorem four_prime_square_growth {q : ℕ} (hq : q.Prime) (h3 : 3≤q) :
    2*(4*q^2) < delta (4*q^2) := by
  have h2 : Nat.Prime 2 := by decide
  have hc : (2:ℕ).Coprime q := (Nat.coprime_primes h2 hq).mpr (by omega)
  have hc4 : (4:ℕ).Coprime (q^2) := by simpa using (hc.pow_left 2).pow_right 2
  have h := delta_gcdAF (n:=4*q^2) (by positivity)
  rw [gcdAF_mul.map_mul_of_coprime hc4] at h
  have e4 : gcdAF 4=8 := by simpa using gcdAF_prime_power h2 1
  have eq := gcdAF_prime_power hq 1
  norm_num at eq
  rw [e4,eq] at h
  have hs : q-1+1=q := by omega
  have hsub : 2*(4*q^2)-1+1=2*(4*q^2) := by have := pow_pos hq.pos 2; omega
  have hb : 2*q≤q^2 := by nlinarith [Nat.mul_le_mul_right q h3]
  nlinarith

-- Only bounded base values, derived from the closed formula.
theorem delta_sixteen : delta 16=17 := by
  have h := delta_gcdAF (n:=16) (by decide)
  have e := gcdAF_prime_power (p:=2) (by decide) 3
  norm_num at e h
  omega

theorem delta_sixtyfour : delta 64=129 := by
  have h := delta_gcdAF (n:=64) (by decide)
  have e := gcdAF_prime_power (p:=2) (by decide) 5
  norm_num at e h
  omega

theorem multiple_four_growth {n : ℕ} (hn : 16≤n) (h4 : 4∣n) : n<delta n := by
  obtain ⟨s,hs⟩ := h4
  have hn0 : 0 < n := by omega
  have hs4 : 2^2 ≤ s := by
    change 4 ≤ s
    omega
  rcases odd_prime_or_two_power 2 s hs4 with h | ⟨q,hq,hq3,hqd⟩
  · obtain ⟨t,ht⟩ := h
    have hd : 16 ∣ n := ⟨t,by rw [hs,ht]; ring⟩
    have hg : 16 < delta 16 := by rw [delta_sixteen]; decide
    exact lift_growth (by decide) hn0 hd hg
  · obtain ⟨t,ht⟩ := hqd
    have hd : 4*q ∣ n := ⟨t,by rw [hs,ht]; ring⟩
    exact lift_growth (by positivity) hn0 hd (four_prime_growth hq hq3)

-- A direct proof of the two-step gain on large odd prime squares.
theorem large_square_growth {p : ℕ} (hp : p.Prime) (hp7 : 7≤p) (hodd : p%2=1) :
    p^2 < delta (delta (p^2)) := by
  rw [delta_prime_square hp]
  let s := (p-1)/2
  have hs : p-1=2*s := by dsimp [s]; omega
  have hs3 : 3 ≤ s := by omega
  have hg : 2*((p-1)^2)<delta ((p-1)^2) := by
    have hp1 : 0 < p-1 := by omega
    have hh : 0 < (p-1)^2 := pow_pos hp1 2
    by_cases e : s=3
    · have hd : 4*3^2 ∣ (p-1)^2 := ⟨1,by rw [hs,e] <;> norm_num⟩
      exact lift_double_growth (by decide) hh hd (four_prime_square_growth (q:=3) (by decide) (by decide))
    · have hs4 : 2^2 ≤ s := by
        change 4 ≤ s
        omega
      rcases odd_prime_or_two_power 2 s hs4 with h | ⟨q,hq,hq3,hqd⟩
      · obtain ⟨t,ht⟩ := h
        have hd : 64 ∣ (p-1)^2 := ⟨t^2,by rw [hs,ht]; ring⟩
        have hg64 : 2*64 < delta 64 := by rw [delta_sixtyfour]; decide
        exact lift_double_growth (by decide) hh hd hg64
      · obtain ⟨t,ht⟩ := hqd
        have hd : 4*q^2 ∣ (p-1)^2 := ⟨t^2,by rw [hs,ht]; ring⟩
        exact lift_double_growth (by positivity) hh hd (four_prime_square_growth hq hq3)
  have hsq : p^2 < 2*((p-1)^2) := by
    let r := p-7
    have ep : p = r+7 := by dsimp [r]; omega
    have es : p-1 = r+6 := by dsimp [r]; omega
    rw [es,ep]
    nlinarith [Nat.zero_le r, Nat.zero_le (r*r)]
  exact lt_trans hsq hg


-- Dynamical assembly. The odd orbit case is isolated from the arithmetic proofs.
def orbit (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,x => x
  | k+1,x => f (orbit f k x)

def NoPositiveCycle (f : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0<n → ∀ k : ℕ, 0<k → orbit f k n ≠ n

theorem orbit_add (f : ℕ → ℕ) (i j x : ℕ) :
    orbit f (i+j) x = orbit f j (orbit f i x) := by
  induction j with
  | zero => simp [orbit]
  | succ j ih => simp [Nat.add_succ,orbit,ih]

theorem odd_of_dvd_odd {d n : ℕ} (hd : d∣n) (hn : n%2=1) : d%2=1 := by
  obtain ⟨t,rfl⟩ := hd
  by_contra h
  have hh : d%2=0 := by omega
  rw [Nat.mul_mod,hh,zero_mul,Nat.zero_mod] at hn
  omega

theorem odd_composite_jump {n : ℕ} (hn : 0<n) (hnodd : n%2=1)
    (hg : n<delta n) (h15 : 15≤n) :
    n<delta (delta n) ∧ n≤2*delta n := by
  have hm := delta_mod_four hn
  have h4 : ¬4∣n := by omega
  rw [if_neg h4] at hm
  have h := multiple_four_growth (n:=delta n) (by omega) (by omega)
  omega

theorem odd_step {n : ℕ} (hodd : n%2=1)
    (alive : ∀ k, orbit delta k n ≠ 0) :
    n < delta (delta n) ∧ n ≤ 2*delta n ∧ delta (delta n)%2=1 := by
  have hn : 0<n := by omega
  have h1 : delta n≠0 := alive 1
  have h2 : delta (delta n)≠0 := alive 2
  have hm := delta_mod_four hn
  rw [if_neg (show ¬4∣n by omega)] at hm
  have hmo := delta_mod_four (n:=delta n) (by omega)
  rw [if_pos (show 4∣delta n by omega)] at hmo
  have hout : delta (delta n)%2=1 := by omega
  refine ⟨?_,?_,hout⟩
  all_goals
    have hn1 : n≠1 := by
      intro e
      exact h1 (by rw [e]; decide)
    rcases factor_shape (n:=n) (by omega) with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩ | ⟨p,hp,hpd⟩ | ⟨p,q,hp,hq,hne,hpq⟩
    · exact (h1 (delta_prime hp)).elim
    · have hpo : p%2=1 := odd_of_dvd_odd (n:=p^2) ⟨p,by ring⟩ hodd
      have hp2 := hp.two_le
      by_cases e3 : p=3
      · subst p
        exact (alive 3 (by decide)).elim
      by_cases e5 : p=5
      · subst p
        exact (alive 3 (by decide)).elim
      have hp7 : 7≤p := by omega
      first
      | exact large_square_growth hp hp7 hpo
      | rw [delta_prime_square hp]
        have hs : p-1+1=p := by omega
        have ht : p-7+7=p := by omega
        nlinarith [Nat.zero_le ((p-7)^2)]
    · have hpo : p%2=1 := odd_of_dvd_odd (Nat.dvd_trans ⟨p^2,by ring⟩ hpd) hodd
      have hp2 := hp.two_le
      have hp3 : 3≤p := by omega
      have hp3pos : 0<p^3 := by positivity
      have hg := lift_growth hp3pos hn hpd (prime_cube_growth hp hp3)
      have hle := Nat.le_of_dvd hn hpd
      have hp27 : 27≤p^3 := by calc
        27 = (3:ℕ)^3 := by decide
        _ ≤ p^3 := by gcongr
      have hj := odd_composite_jump hn hodd hg (by omega)
      first | exact hj.1 | exact hj.2
    · have hpo : p%2=1 := odd_of_dvd_odd (Nat.dvd_trans (Nat.dvd_mul_right p q) hpq) hodd
      have hqo : q%2=1 := odd_of_dvd_odd (Nat.dvd_trans (Nat.dvd_mul_left q p) hpq) hodd
      have hp2 := hp.two_le
      have hq2 := hq.two_le
      have hp3 : 3≤p := by omega
      have hq3 : 3≤q := by omega
      have hg := lift_growth (Nat.mul_pos hp.pos hq.pos) hn hpq
        (distinct_primes_growth hp hq hp3 hq3 hne hpo hqo)
      have hle := Nat.le_of_dvd hn hpq
      have h15 : 15≤p*q := by
        have he : 5≤p ∨ 5≤q := by omega
        rcases he with he | he
        · calc
            15 = 5*3 := by decide
            _ ≤ p*q := by gcongr
        · calc
            15 = 3*5 := by decide
            _ ≤ p*q := by gcongr
      have hj := odd_composite_jump hn hodd hg (by omega)
      first | exact hj.1 | exact hj.2

theorem odd_stage {n : ℕ} (alive : ∀ k, orbit delta k n ≠ 0) :
    ∃ j : ℕ, j≤2 ∧ orbit delta j n%2=1 := by
  have hn : 0<n := by have h := alive 0; change n≠0 at h; omega
  have hm := delta_mod_four hn
  by_cases h4 : 4∣n
  · rw [if_pos h4] at hm
    exact ⟨1,by decide,by change delta n%2=1; omega⟩
  · rw [if_neg h4] at hm
    have h1 : 0<delta n := by have h := alive 1; change delta n≠0 at h; omega
    have h2 := delta_mod_four h1
    rw [if_pos (show 4∣delta n by omega)] at h2
    exact ⟨2,by decide,by change delta (delta n)%2=1; omega⟩

theorem odd_subsequence {n j : ℕ} (alive : ∀ k, orbit delta k n ≠ 0)
    (hj : orbit delta j n%2=1) (k : ℕ) :
    k ≤ orbit delta (j+2*k) n ∧ orbit delta (j+2*k) n%2=1 ∧
      orbit delta (j+2*k) n ≤ 2*orbit delta (j+2*k+1) n := by
  have hstate : ∀ i, orbit delta (j+2*i) n%2=1 ∧ i≤orbit delta (j+2*i) n := by
    intro i
    induction i with
    | zero => simpa using (show orbit delta j n%2=1 ∧ 0≤orbit delta j n from ⟨hj,Nat.zero_le _⟩)
    | succ i ih =>
      have ha : ∀ t, orbit delta t (orbit delta (j+2*i) n) ≠ 0 := by
        intro t
        rw [← orbit_add]
        exact alive _
      have hstep := odd_step ih.1 ha
      have he : j+2*(i+1)=(j+2*i)+2 := by omega
      rw [he,orbit_add delta (j+2*i) 2 n]
      change delta (delta (orbit delta (j+2*i) n))%2=1 ∧ i+1≤delta (delta (orbit delta (j+2*i) n))
      exact ⟨hstep.2.2,by omega⟩
  have hs := hstate k
  have ha : ∀ t, orbit delta t (orbit delta (j+2*k) n) ≠ 0 := by
    intro t
    rw [← orbit_add]
    exact alive _
  have hstep := odd_step hs.1 ha
  refine ⟨hs.2,hs.1,?_⟩
  rw [orbit_add delta (j+2*k) 1 n]
  exact hstep.2.1

theorem termination_or_divergence (n : ℕ) :
    (∃ k, orbit delta k n=0) ∨
      ∀ B : ℕ, ∃ N : ℕ, ∀ k≥N, B≤orbit delta k n := by
  classical
  by_cases hz : ∃ k, orbit delta k n=0
  · exact Or.inl hz
  · have alive : ∀ k, orbit delta k n≠0 := fun k hk => hz ⟨k,hk⟩
    obtain ⟨j,_,hj⟩ := odd_stage alive
    right
    intro B
    refine ⟨j+4*B,?_⟩
    intro k hk
    let t := (k-j)/2
    have ht : 2*B≤t := by dsimp [t]; omega
    have hsplit : k=j+2*t ∨ k=j+2*t+1 := by dsimp [t]; omega
    have hs := odd_subsequence alive hj t
    rcases hsplit with e | e
    · rw [e]; omega
    · rw [e]; omega

theorem escape (n : ℕ) (hn : 0<n) :
    ∃ k, orbit delta k n=0 ∨ n<orbit delta k n := by
  rcases termination_or_divergence n with ⟨k,hk⟩ | h
  · exact ⟨k,Or.inl hk⟩
  · obtain ⟨N,hN⟩ := h (n+1)
    exact ⟨N,Or.inr (by have := hN N le_rfl; omega)⟩

-- Finite-cycle exclusion for a map with the escape property.
theorem orbit_zero (f : ℕ → ℕ) (h : f 0 = 0) (k : ℕ) :
    orbit f k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [orbit, ih, h]

theorem period_multiple (f : ℕ → ℕ) {p x : ℕ}
    (h : orbit f p x = x) (k : ℕ) : orbit f (p * k) x = x := by
  induction k with
  | zero => simp [orbit]
  | succ k ih => rw [Nat.mul_succ, orbit_add, ih, h]

theorem orbit_mod (f : ℕ → ℕ) {p x : ℕ}
    (h : orbit f p x = x) (j : ℕ) : orbit f j x = orbit f (j % p) x := by
  have he : p * (j / p) + j % p = j := by
    rw [Nat.add_comm, Nat.mod_add_div]
  calc
    orbit f j x = orbit f (p * (j / p) + j % p) x := congrArg (fun k => orbit f k x) he.symm
    _ = orbit f (j % p) (orbit f (p * (j / p)) x) := orbit_add f _ _ _
    _ = orbit f (j % p) x := by rw [period_multiple f h]

-- A finite positive cycle cannot satisfy a local escape certificate at every vertex.
theorem no_positive_cycle_of_escape (f : ℕ → ℕ) (h0 : f 0 = 0)
    (escape : ∀ n : ℕ, 0 < n → ∃ j : ℕ, orbit f j n = 0 ∨ n < orbit f j n) :
    NoPositiveCycle f := by
  classical
  intro x hx p hp hr
  let s := (Finset.range p).image (fun i => orbit f i x)
  have hxs : x ∈ s := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, rfl⟩
  have hs : s.Nonempty := ⟨x, hxs⟩
  let m := s.max' hs
  have hm : m ∈ s := Finset.max'_mem s hs
  have hmx : x ≤ m := Finset.le_max' s x hxs
  have hmpos : 0 < m := lt_of_lt_of_le hx hmx
  have allmem (j : ℕ) : orbit f j x ∈ s := by
    apply Finset.mem_image.mpr
    exact ⟨j % p, Finset.mem_range.mpr (Nat.mod_lt j hp), (orbit_mod f hr j).symm⟩
  have hnonzero (j : ℕ) : orbit f j x ≠ 0 := by
    intro hz
    have hz' : orbit f (j % p) x = 0 := (orbit_mod f hr j).symm.trans hz
    have hlt : j % p < p := Nat.mod_lt j hp
    have hsplit : j % p + (p - j % p) = p := by omega
    have hkill : orbit f p x = 0 := by
      calc
        orbit f p x = orbit f (j % p + (p - j % p)) x := congrArg (fun k => orbit f k x) hsplit.symm
        _ = orbit f (p - j % p) (orbit f (j % p) x) := orbit_add f _ _ _
        _ = 0 := by rw [hz', orbit_zero f h0]
    omega
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
  obtain ⟨j, hj⟩ := escape m hmpos
  have htransport : orbit f (i + j) x = orbit f j m := by rw [orbit_add, hi]
  rcases hj with hz | hgt
  · exact hnonzero (i + j) (htransport.trans hz)
  · have hb : orbit f (i + j) x ≤ m := Finset.le_max' s _ (allmem (i + j))
    omega


theorem no_positive_periodic_orbit : NoPositiveCycle delta :=
  no_positive_cycle_of_escape delta delta_zero escape

end MRS13
