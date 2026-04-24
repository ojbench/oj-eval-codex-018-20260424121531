/**
 * @file evaluation.cpp
 * @brief Expression evaluation implementation for the Scheme interpreter
 * @author luke36
 * 
 * This file implements evaluation methods for all expression types in the Scheme
 * interpreter. Functions are organized according to ExprType enumeration order
 * from Def.hpp for consistency and maintainability.
 */

#include "value.hpp"
#include "expr.hpp" 
#include "RE.hpp"
#include "syntax.hpp"
#include <cstring>
#include <vector>
#include <map>
#include <climits>
#include <cstdio>

extern std::map<std::string, ExprType> primitives;
extern std::map<std::string, ExprType> reserved_words;

Value Fixnum::eval(Assoc &e) { // evaluation of a fixnum
    return IntegerV(n);
}

Value RationalNum::eval(Assoc &e) { // evaluation of a rational number
    return RationalV(numerator, denominator);
}

Value StringExpr::eval(Assoc &e) { // evaluation of a string
    return StringV(s);
}

Value True::eval(Assoc &e) { // evaluation of #t
    return BooleanV(true);
}

Value False::eval(Assoc &e) { // evaluation of #f
    return BooleanV(false);
}

Value MakeVoid::eval(Assoc &e) { // (void)
    return VoidV();
}

Value Exit::eval(Assoc &e) { // (exit)
    return TerminateV();
}

Value Unary::eval(Assoc &e) { // evaluation of single-operator primitive
    return evalRator(rand->eval(e));
}

Value Binary::eval(Assoc &e) { // evaluation of two-operators primitive
    return evalRator(rand1->eval(e), rand2->eval(e));
}

Value Variadic::eval(Assoc &e) { // evaluation of multi-operator primitive
    std::vector<Value> args;
    args.reserve(rands.size());
    for (auto &ex : rands) args.push_back(ex->eval(e));
    return evalRator(args);
}

Value Var::eval(Assoc &e) { // evaluation of variable
    // TODO: TO identify the invalid variable
    // We request all valid variable just need to be a symbol,you should promise:
    //The first character of a variable name cannot be a digit or any character from the set: {.@}
    //If a string can be recognized as a number, it will be prioritized as a number. For example: 1, -1, +123, .123, +124., 1e-3
    //Variable names can overlap with primitives and reserve_words
    //Variable names can contain any non-whitespace characters except #, ', ", `, but the first character cannot be a digit
    //When a variable is not defined in the current scope, your interpreter should output RuntimeError
    
    Value matched_value = find(x, e);
    if (matched_value.get() == nullptr) {
        if (primitives.count(x)) {
             static std::map<ExprType, std::pair<Expr, std::vector<std::string>>> primitive_map = {
                    {E_VOID,     {new MakeVoid(), {}}},
                    {E_EXIT,     {new Exit(), {}}},
                    {E_BOOLQ,    {new IsBoolean(new Var("parm")), {"parm"}}},
                    {E_INTQ,     {new IsFixnum(new Var("parm")), {"parm"}}},
                    {E_NULLQ,    {new IsNull(new Var("parm")), {"parm"}}},
                    {E_PAIRQ,    {new IsPair(new Var("parm")), {"parm"}}},
                    {E_PROCQ,    {new IsProcedure(new Var("parm")), {"parm"}}},
                    {E_SYMBOLQ,  {new IsSymbol(new Var("parm")), {"parm"}}},
                    {E_STRINGQ,  {new IsString(new Var("parm")), {"parm"}}},
                    {E_DISPLAY,  {new Display(new Var("parm")), {"parm"}}},
                    {E_PLUS,     {new PlusVar({}),  {}}},
                    {E_MINUS,    {new MinusVar({}), {}}},
                    {E_MUL,      {new MultVar({}),  {}}},
                    {E_DIV,      {new DivVar({}),   {}}},
                    {E_MODULO,   {new Modulo(new Var("parm1"), new Var("parm2")), {"parm1","parm2"}}},
                    {E_EXPT,     {new Expt(new Var("parm1"), new Var("parm2")), {"parm1","parm2"}}},
                    {E_EQQ,      {new EqualVar({}), {}}},
            };

            auto it = primitive_map.find(primitives[x]);
            if (it != primitive_map.end()) {
                // Return a procedure closure for the primitive
                const auto &proto = it->second;
                return ProcedureV(proto.second, proto.first, e);
            }
      }
    }
    return matched_value;
}

Value Plus::evalRator(const Value &rand1, const Value &rand2) { // +
    if (rand1->v_type == V_INT && rand2->v_type == V_INT) {
        int a = dynamic_cast<Integer*>(rand1.get())->n;
        int b = dynamic_cast<Integer*>(rand2.get())->n;
        return IntegerV(a + b);
    }
    if ((rand1->v_type == V_INT || rand1->v_type == V_RATIONAL) && (rand2->v_type == V_INT || rand2->v_type == V_RATIONAL)) {
        // Convert both to rational and add
        int n1, d1, n2, d2;
        if (rand1->v_type == V_INT) { n1 = dynamic_cast<Integer*>(rand1.get())->n; d1 = 1; }
        else { auto r = dynamic_cast<Rational*>(rand1.get()); n1 = r->numerator; d1 = r->denominator; }
        if (rand2->v_type == V_INT) { n2 = dynamic_cast<Integer*>(rand2.get())->n; d2 = 1; }
        else { auto r = dynamic_cast<Rational*>(rand2.get()); n2 = r->numerator; d2 = r->denominator; }
        int num = n1 * d2 + n2 * d1;
        int den = d1 * d2;
        return RationalV(num, den);
    }
    throw(RuntimeError("Wrong typename"));
}

Value Minus::evalRator(const Value &rand1, const Value &rand2) { // -
    if (rand1->v_type == V_INT && rand2->v_type == V_INT) {
        int a = dynamic_cast<Integer*>(rand1.get())->n;
        int b = dynamic_cast<Integer*>(rand2.get())->n;
        return IntegerV(a - b);
    }
    if ((rand1->v_type == V_INT || rand1->v_type == V_RATIONAL) && (rand2->v_type == V_INT || rand2->v_type == V_RATIONAL)) {
        int n1, d1, n2, d2;
        if (rand1->v_type == V_INT) { n1 = dynamic_cast<Integer*>(rand1.get())->n; d1 = 1; }
        else { auto r = dynamic_cast<Rational*>(rand1.get()); n1 = r->numerator; d1 = r->denominator; }
        if (rand2->v_type == V_INT) { n2 = dynamic_cast<Integer*>(rand2.get())->n; d2 = 1; }
        else { auto r = dynamic_cast<Rational*>(rand2.get()); n2 = r->numerator; d2 = r->denominator; }
        int num = n1 * d2 - n2 * d1;
        int den = d1 * d2;
        return RationalV(num, den);
    }
    throw(RuntimeError("Wrong typename"));
}

Value Mult::evalRator(const Value &rand1, const Value &rand2) { // *
    if (rand1->v_type == V_INT && rand2->v_type == V_INT) {
        int a = dynamic_cast<Integer*>(rand1.get())->n;
        int b = dynamic_cast<Integer*>(rand2.get())->n;
        return IntegerV(a * b);
    }
    if ((rand1->v_type == V_INT || rand1->v_type == V_RATIONAL) && (rand2->v_type == V_INT || rand2->v_type == V_RATIONAL)) {
        int n1, d1, n2, d2;
        if (rand1->v_type == V_INT) { n1 = dynamic_cast<Integer*>(rand1.get())->n; d1 = 1; }
        else { auto r = dynamic_cast<Rational*>(rand1.get()); n1 = r->numerator; d1 = r->denominator; }
        if (rand2->v_type == V_INT) { n2 = dynamic_cast<Integer*>(rand2.get())->n; d2 = 1; }
        else { auto r = dynamic_cast<Rational*>(rand2.get()); n2 = r->numerator; d2 = r->denominator; }
        int num = n1 * n2;
        int den = d1 * d2;
        return RationalV(num, den);
    }
    throw(RuntimeError("Wrong typename"));
}

Value Div::evalRator(const Value &rand1, const Value &rand2) { // /
    // Division by zero checked by RationalV (den=0)
    if (rand1->v_type == V_INT && rand2->v_type == V_INT) {
        int a = dynamic_cast<Integer*>(rand1.get())->n;
        int b = dynamic_cast<Integer*>(rand2.get())->n;
        if (b == 0) throw(RuntimeError("Division by zero"));
        // If divisible, return int; else rational
        if (a % b == 0) return IntegerV(a / b);
        return RationalV(a, b);
    }
    if ((rand1->v_type == V_INT || rand1->v_type == V_RATIONAL) && (rand2->v_type == V_INT || rand2->v_type == V_RATIONAL)) {
        int n1, d1, n2, d2;
        if (rand1->v_type == V_INT) { n1 = dynamic_cast<Integer*>(rand1.get())->n; d1 = 1; }
        else { auto r = dynamic_cast<Rational*>(rand1.get()); n1 = r->numerator; d1 = r->denominator; }
        if (rand2->v_type == V_INT) { n2 = dynamic_cast<Integer*>(rand2.get())->n; d2 = 1; }
        else { auto r = dynamic_cast<Rational*>(rand2.get()); n2 = r->numerator; d2 = r->denominator; }
        if (n2 == 0) throw(RuntimeError("Division by zero"));
        int num = n1 * d2;
        int den = d1 * n2;
        return RationalV(num, den);
    }
    throw(RuntimeError("Wrong typename"));
}

Value Modulo::evalRator(const Value &rand1, const Value &rand2) { // modulo
    if (rand1->v_type == V_INT && rand2->v_type == V_INT) {
        int dividend = dynamic_cast<Integer*>(rand1.get())->n;
        int divisor = dynamic_cast<Integer*>(rand2.get())->n;
        if (divisor == 0) {
            throw(RuntimeError("Division by zero"));
        }
        return IntegerV(dividend % divisor);
    }
    throw(RuntimeError("modulo is only defined for integers"));
}

Value PlusVar::evalRator(const std::vector<Value> &args) { // + with multiple args
    if (args.empty()) return IntegerV(0);
    Value acc = args[0];
    for (size_t i = 1; i < args.size(); ++i) acc = Plus(nullptr, nullptr).evalRator(acc, args[i]);
    return acc;
}

Value MinusVar::evalRator(const std::vector<Value> &args) { // - with multiple args
    if (args.empty()) throw(RuntimeError("Wrong number of arguments for -"));
    if (args.size() == 1) {
        // Unary negation: 0 - x
        return Minus(nullptr, nullptr).evalRator(IntegerV(0), args[0]);
    }
    Value acc = args[0];
    for (size_t i = 1; i < args.size(); ++i) acc = Minus(nullptr, nullptr).evalRator(acc, args[i]);
    return acc;
}

Value MultVar::evalRator(const std::vector<Value> &args) { // * with multiple args
    if (args.empty()) return IntegerV(1);
    Value acc = args[0];
    for (size_t i = 1; i < args.size(); ++i) acc = Mult(nullptr, nullptr).evalRator(acc, args[i]);
    return acc;
}

Value DivVar::evalRator(const std::vector<Value> &args) { // / with multiple args
    if (args.empty()) throw(RuntimeError("Wrong number of arguments for /"));
    if (args.size() == 1) {
        // reciprocal: 1 / x
        return Div(nullptr, nullptr).evalRator(IntegerV(1), args[0]);
    }
    Value acc = args[0];
    for (size_t i = 1; i < args.size(); ++i) acc = Div(nullptr, nullptr).evalRator(acc, args[i]);
    return acc;
}

Value Expt::evalRator(const Value &rand1, const Value &rand2) { // expt
    if (rand1->v_type == V_INT && rand2->v_type == V_INT) {
        int base = dynamic_cast<Integer*>(rand1.get())->n;
        int exponent = dynamic_cast<Integer*>(rand2.get())->n;
        
        if (exponent < 0) {
            throw(RuntimeError("Negative exponent not supported for integers"));
        }
        if (base == 0 && exponent == 0) {
            throw(RuntimeError("0^0 is undefined"));
        }
        
        long long result = 1;
        long long b = base;
        int exp = exponent;
        
        while (exp > 0) {
            if (exp % 2 == 1) {
                result *= b;
                if (result > INT_MAX || result < INT_MIN) {
                    throw(RuntimeError("Integer overflow in expt"));
                }
            }
            b *= b;
            if (b > INT_MAX || b < INT_MIN) {
                if (exp > 1) {
                    throw(RuntimeError("Integer overflow in expt"));
                }
            }
            exp /= 2;
        }
        
        return IntegerV((int)result);
    }
    throw(RuntimeError("Wrong typename"));
}

//A FUNCTION TO SIMPLIFY THE COMPARISON WITH INTEGER AND RATIONAL NUMBER
int compareNumericValues(const Value &v1, const Value &v2) {
    if (v1->v_type == V_INT && v2->v_type == V_INT) {
        int n1 = dynamic_cast<Integer*>(v1.get())->n;
        int n2 = dynamic_cast<Integer*>(v2.get())->n;
        return (n1 < n2) ? -1 : (n1 > n2) ? 1 : 0;
    }
    else if (v1->v_type == V_RATIONAL && v2->v_type == V_INT) {
        Rational* r1 = dynamic_cast<Rational*>(v1.get());
        int n2 = dynamic_cast<Integer*>(v2.get())->n;
        int left = r1->numerator;
        int right = n2 * r1->denominator;
        return (left < right) ? -1 : (left > right) ? 1 : 0;
    }
    else if (v1->v_type == V_INT && v2->v_type == V_RATIONAL) {
        int n1 = dynamic_cast<Integer*>(v1.get())->n;
        Rational* r2 = dynamic_cast<Rational*>(v2.get());
        int left = n1 * r2->denominator;
        int right = r2->numerator;
        return (left < right) ? -1 : (left > right) ? 1 : 0;
    }
    else if (v1->v_type == V_RATIONAL && v2->v_type == V_RATIONAL) {
        Rational* r1 = dynamic_cast<Rational*>(v1.get());
        Rational* r2 = dynamic_cast<Rational*>(v2.get());
        int left = r1->numerator * r2->denominator;
        int right = r2->numerator * r1->denominator;
        return (left < right) ? -1 : (left > right) ? 1 : 0;
    }
    throw RuntimeError("Wrong typename in numeric comparison");
}

Value Less::evalRator(const Value &rand1, const Value &rand2) { // <
    int cmp = compareNumericValues(rand1, rand2);
    return BooleanV(cmp < 0);
}

Value LessEq::evalRator(const Value &rand1, const Value &rand2) { // <=
    int cmp = compareNumericValues(rand1, rand2);
    return BooleanV(cmp <= 0);
}

Value Equal::evalRator(const Value &rand1, const Value &rand2) { // =
    int cmp = compareNumericValues(rand1, rand2);
    return BooleanV(cmp == 0);
}

Value GreaterEq::evalRator(const Value &rand1, const Value &rand2) { // >=
    int cmp = compareNumericValues(rand1, rand2);
    return BooleanV(cmp >= 0);
}

Value Greater::evalRator(const Value &rand1, const Value &rand2) { // >
    int cmp = compareNumericValues(rand1, rand2);
    return BooleanV(cmp > 0);
}

Value LessVar::evalRator(const std::vector<Value> &args) { // < with multiple args
    if (args.size() < 2) return BooleanV(true);
    for (size_t i = 1; i < args.size(); ++i) if (!(compareNumericValues(args[i-1], args[i]) < 0)) return BooleanV(false);
    return BooleanV(true);
}

Value LessEqVar::evalRator(const std::vector<Value> &args) { // <= with multiple args
    if (args.size() < 2) return BooleanV(true);
    for (size_t i = 1; i < args.size(); ++i) if (!(compareNumericValues(args[i-1], args[i]) <= 0)) return BooleanV(false);
    return BooleanV(true);
}

Value EqualVar::evalRator(const std::vector<Value> &args) { // = with multiple args
    if (args.size() < 2) return BooleanV(true);
    for (size_t i = 1; i < args.size(); ++i) if (!(compareNumericValues(args[i-1], args[i]) == 0)) return BooleanV(false);
    return BooleanV(true);
}

Value GreaterEqVar::evalRator(const std::vector<Value> &args) { // >= with multiple args
    if (args.size() < 2) return BooleanV(true);
    for (size_t i = 1; i < args.size(); ++i) if (!(compareNumericValues(args[i-1], args[i]) >= 0)) return BooleanV(false);
    return BooleanV(true);
}

Value GreaterVar::evalRator(const std::vector<Value> &args) { // > with multiple args
    if (args.size() < 2) return BooleanV(true);
    for (size_t i = 1; i < args.size(); ++i) if (!(compareNumericValues(args[i-1], args[i]) > 0)) return BooleanV(false);
    return BooleanV(true);
}

Value Cons::evalRator(const Value &rand1, const Value &rand2) { // cons
    return PairV(rand1, rand2);
}

Value ListFunc::evalRator(const std::vector<Value> &args) { // list function
    Value lst = NullV();
    for (int i = (int)args.size() - 1; i >= 0; --i) lst = PairV(args[i], lst);
    return lst;
}

Value IsList::evalRator(const Value &rand) { // list?
    // Proper list if ends with Null
    Value cur = rand;
    while (cur.get() != nullptr && cur->v_type == V_PAIR) {
        cur = dynamic_cast<Pair*>(cur.get())->cdr;
    }
    return BooleanV(cur->v_type == V_NULL);
}

Value Car::evalRator(const Value &rand) { // car
    if (rand->v_type != V_PAIR) throw RuntimeError("car expects pair");
    return dynamic_cast<Pair*>(rand.get())->car;
}

Value Cdr::evalRator(const Value &rand) { // cdr
    if (rand->v_type != V_PAIR) throw RuntimeError("cdr expects pair");
    return dynamic_cast<Pair*>(rand.get())->cdr;
}

Value SetCar::evalRator(const Value &rand1, const Value &rand2) { // set-car!
    if (rand1->v_type != V_PAIR) throw RuntimeError("set-car!: expects pair");
    Pair* p = dynamic_cast<Pair*>(rand1.get());
    p->car = rand2;
    return VoidV();
}

Value SetCdr::evalRator(const Value &rand1, const Value &rand2) { // set-cdr!
   if (rand1->v_type != V_PAIR) throw RuntimeError("set-cdr!: expects pair");
   Pair* p = dynamic_cast<Pair*>(rand1.get());
   p->cdr = rand2;
   return VoidV();
}

Value IsEq::evalRator(const Value &rand1, const Value &rand2) { // eq?
    // Check if type is Integer
    if (rand1->v_type == V_INT && rand2->v_type == V_INT) {
        return BooleanV((dynamic_cast<Integer*>(rand1.get())->n) == (dynamic_cast<Integer*>(rand2.get())->n));
    }
    // Check if type is Boolean
    else if (rand1->v_type == V_BOOL && rand2->v_type == V_BOOL) {
        return BooleanV((dynamic_cast<Boolean*>(rand1.get())->b) == (dynamic_cast<Boolean*>(rand2.get())->b));
    }
    // Check if type is Symbol
    else if (rand1->v_type == V_SYM && rand2->v_type == V_SYM) {
        return BooleanV((dynamic_cast<Symbol*>(rand1.get())->s) == (dynamic_cast<Symbol*>(rand2.get())->s));
    }
    // Check if type is Null or Void
    else if ((rand1->v_type == V_NULL && rand2->v_type == V_NULL) ||
             (rand1->v_type == V_VOID && rand2->v_type == V_VOID)) {
        return BooleanV(true);
    } else {
        return BooleanV(rand1.get() == rand2.get());
    }
}

Value IsBoolean::evalRator(const Value &rand) { // boolean?
    return BooleanV(rand->v_type == V_BOOL);
}

Value IsFixnum::evalRator(const Value &rand) { // number?
    return BooleanV(rand->v_type == V_INT);
}

Value IsNull::evalRator(const Value &rand) { // null?
    return BooleanV(rand->v_type == V_NULL);
}

Value IsPair::evalRator(const Value &rand) { // pair?
    return BooleanV(rand->v_type == V_PAIR);
}

Value IsProcedure::evalRator(const Value &rand) { // procedure?
    return BooleanV(rand->v_type == V_PROC);
}

Value IsSymbol::evalRator(const Value &rand) { // symbol?
    return BooleanV(rand->v_type == V_SYM);
}

Value IsString::evalRator(const Value &rand) { // string?
    return BooleanV(rand->v_type == V_STRING);
}

Value Begin::eval(Assoc &e) {
    Value last = VoidV();
    for (auto &ex : es) last = ex->eval(e);
    return last;
}

static Value quotedToValue(const Syntax &sx) {
    if (auto num = dynamic_cast<Number*>(sx.get())) return IntegerV(num->n);
    if (auto rat = dynamic_cast<RationalSyntax*>(sx.get())) return RationalV(rat->numerator, rat->denominator);
    if (dynamic_cast<TrueSyntax*>(sx.get())) return BooleanV(true);
    if (dynamic_cast<FalseSyntax*>(sx.get())) return BooleanV(false);
    if (auto str = dynamic_cast<StringSyntax*>(sx.get())) return StringV(str->s);
    if (auto sym = dynamic_cast<SymbolSyntax*>(sx.get())) return SymbolV(sym->s);
    if (auto lst = dynamic_cast<List*>(sx.get())) {
        int dot_index = -1;
        for (int i = 0; i < (int)lst->stxs.size(); ++i) {
            if (auto ss = dynamic_cast<SymbolSyntax*>(lst->stxs[i].get())) {
                if (ss->s == ".") {
                    if (dot_index != -1) throw RuntimeError("Multiple dots in quoted list");
                    dot_index = i;
                }
            }
        }
        if (dot_index == -1) {
            Value tail = NullV();
            for (int i = (int)lst->stxs.size() - 1; i >= 0; --i) tail = PairV(quotedToValue(lst->stxs[i]), tail);
            return tail;
        } else {
            if (dot_index <= 0 || dot_index != (int)lst->stxs.size() - 2) throw RuntimeError("Invalid dotted list");
            Value tail = quotedToValue(lst->stxs.back());
            for (int i = dot_index - 1; i >= 0; --i) tail = PairV(quotedToValue(lst->stxs[i]), tail);
            return tail;
        }
    }
    throw RuntimeError("Unsupported quote form");
}

Value Quote::eval(Assoc& e) {
    return quotedToValue(s);
}

Value AndVar::eval(Assoc &e) { // and with short-circuit evaluation
    // Empty and -> #t
    Value last = BooleanV(true);
    for (auto &ex : rands) {
        last = ex->eval(e);
        if (last->v_type == V_BOOL && !dynamic_cast<Boolean*>(last.get())->b) return BooleanV(false);
    }
    return last;
}

Value OrVar::eval(Assoc &e) { // or with short-circuit evaluation
    // Empty or -> #f
    Value last = BooleanV(false);
    for (auto &ex : rands) {
        last = ex->eval(e);
        if (!(last->v_type == V_BOOL && dynamic_cast<Boolean*>(last.get())->b == false)) return last;
    }
    return last;
}

Value Not::evalRator(const Value &rand) { // not
    // Only #f is falsey
    bool is_false = (rand->v_type == V_BOOL && dynamic_cast<Boolean*>(rand.get())->b == false);
    return BooleanV(!is_false);
}

Value If::eval(Assoc &e) {
    Value pred = cond->eval(e);
    bool is_true = !(pred->v_type == V_BOOL && dynamic_cast<Boolean*>(pred.get())->b == false);
    if (is_true) return conseq->eval(e);
    else return alter->eval(e);
}

Value Cond::eval(Assoc &env) {
    for (auto &cl : clauses) {
        if (cl.empty()) continue;
        Value v = cl[0]->eval(env);
        if (!(v->v_type == V_BOOL && dynamic_cast<Boolean*>(v.get())->b == false)) {
            if (cl.size() == 1) return v; // single condition without clause
            Value last = VoidV();
            for (size_t i = 1; i < cl.size(); ++i) last = cl[i]->eval(env);
            return last;
        }
    }
    return VoidV();
}

Value Lambda::eval(Assoc &env) { 
    return ProcedureV(x, e, env);
}

Value Apply::eval(Assoc &e) {
    Value proc = rator->eval(e);
    if (proc->v_type != V_PROC) {throw RuntimeError("Attempt to apply a non-procedure");}

    Procedure* clos_ptr = dynamic_cast<Procedure*>(proc.get());
    
    //TODO: TO COMPLETE THE ARGUMENT PARSER LOGIC
    std::vector<Value> args;
    for (auto &ex : rand) args.push_back(ex->eval(e));
    // Debug disabled
    // If the procedure body is a Variadic primitive wrapper, evaluate directly
    if (dynamic_cast<Variadic*>(clos_ptr->e.get()) != nullptr && clos_ptr->parameters.empty()) {
        return dynamic_cast<Variadic*>(clos_ptr->e.get())->evalRator(args);
    }
    if (args.size() != clos_ptr->parameters.size()) throw RuntimeError("Wrong number of arguments");
    
    // Bind parameters and evaluate body in extended environment
    Assoc param_env = clos_ptr->env;
    for (size_t i = 0; i < args.size(); ++i) param_env = extend(clos_ptr->parameters[i], args[i], param_env);

    return clos_ptr->e->eval(param_env);
}

Value Define::eval(Assoc &env) {
    // Disallow redefining primitives/reserved as per README for define
    if (primitives.count(var) || reserved_words.count(var)) throw RuntimeError("Cannot define primitive or reserved");
    Value v = e->eval(env);
    env = extend(var, v, env);
    return SymbolV(var);
}

Value Let::eval(Assoc &env) {
    Assoc new_env = env;
    for (auto &p : bind) new_env = extend(p.first, p.second->eval(env), new_env);
    return body->eval(new_env);
}

Value Letrec::eval(Assoc &env) {
    Assoc new_env = env;
    // placeholders
    for (auto &p : bind) new_env = extend(p.first, VoidV(), new_env);
    // evaluate and modify
    for (auto &p : bind) modify(p.first, p.second->eval(new_env), new_env);
    return body->eval(new_env);
}

Value Set::eval(Assoc &env) {
    // find and modify existing binding in the chain
    for (auto i = env; i.get() != nullptr; i = i->next) {
        if (i->x == var) { i->v = e->eval(env); return VoidV(); }
    }
    throw RuntimeError("set!: undefined variable");
}

Value Display::evalRator(const Value &rand) { // display function
    if (rand->v_type == V_STRING) {
        String* str_ptr = dynamic_cast<String*>(rand.get());
        std::cout << str_ptr->s;
    } else {
        rand->show(std::cout);
    }
    
    return VoidV();
}
